# Special functions of matrix argument

A function of matrix argument in this synopsis is usually a scalar function
of the eigenvalues of a symmetric or Hermitian matrix. For example, the
exponential in the hypergeometric hierarchy is $\exp(\mathrm{tr}\,X)$.
Two matrices can enter through the spectrum of their product, or through
their two spectra separately. Averaging over the relative position of
their eigenvectors takes the first kind of dependence into the second.

The central question is what replaces the scalar monomial $x^k$. On a
positive cone, powers of principal minors have simple Laplace transforms.
Averaging these powers gives the spherical polynomials. A choice of scale
then gives the zonal polynomials that occur in the Taylor series of special
functions. The same polynomials diagonalize several of the integrations
that relate one family of functions to another.

The 91 numbered entries in 15 sections give definitions and results without proofs.
The [reference guide](#reference-guide) groups sources from the
[bibliography](SFMAT-bib.md) by mathematical topic.

* [1. Positive matrices and homogeneous spaces](#1-positive-matrices-and-homogeneous-spaces)
* [2. Integration on matrix spaces](#2-integration-on-matrix-spaces)
* [3. Gamma, beta and Riesz integrals](#3-gamma-beta-and-riesz-integrals)
* [4. Laplace transforms and fractional integration](#4-laplace-transforms-and-fractional-integration)
* [5. Spherical functions and zonal polynomials](#5-spherical-functions-and-zonal-polynomials)
* [6. Polynomial identities and integral formulas](#6-polynomial-identities-and-integral-formulas)
* [7. Hypergeometric series](#7-hypergeometric-series)
* [8. Integral transforms of the series](#8-integral-transforms-of-the-series)
* [9. The Gauss function](#9-the-gauss-function)
* [10. Confluent functions](#10-confluent-functions)
* [11. Bessel functions and matrix convolutions](#11-bessel-functions-and-matrix-convolutions)
* [12. Hankel transforms and Laguerre polynomials](#12-hankel-transforms-and-laguerre-polynomials)
* [13. Unitary integrals and determinants](#13-unitary-integrals-and-determinants)
* [14. Matrix distributions and latent roots](#14-matrix-distributions-and-latent-roots)
* [15. Evaluation and asymptotic formulas](#15-evaluation-and-asymptotic-formulas)

## 1. Positive matrices and homogeneous spaces

* **1.1. Matrix cones.** Fix $m\ge1$ and $\mathbb F=\mathbb R,\mathbb C$
  or $\mathbb H$. Put $d=\dim_{\mathbb R}\mathbb F$, $\theta=d/2$ and
  $V=\mathrm{Herm}_m(\mathbb F)$. Write $I$ for the identity,
  $\Omega=\{X\in V:X>0\}$ and $X<Y$ for $Y-X\in\Omega$. The constants
  $$
  n=\dim_{\mathbb R}V=m+\theta m(m-1),\qquad
  h=n/m=1+\theta(m-1),\qquad r=h-1
  $$
  occur in the volume element and in convergence conditions. In the
  real case $h=(m+1)/2$, in the complex case $h=m$, and in the
  quaternionic case $h=2m-1$.

* **1.2. Spectral calculus.** Write $K=U_m(\mathbb F)$ for $O(m)$,
  $U(m)$ or the compact symplectic group $Sp(m)$. Every $X\in V$ is
  $k\,\mathrm{diag}(x_1,\ldots,x_m)k^*$ with $k\in K$ and real $x_i$.
  Put $\Delta(X)=\prod_i x_i$, the Moore determinant in the quaternionic
  case. Write $\mathrm{tr}$ for the real part of the trace on matrices over
  $\mathbb F$, extended complex linearly on complexification, and
  $\mathrm{etr}(X)=\exp(\mathrm{tr}\,X)$. The pairing
  $\langle X,Y\rangle=\mathrm{tr}(XY)$ is Euclidean. The closed cone
  $\overline\Omega$ is self-dual for this pairing.

* **1.3. Congruence and the symmetric space.** The action $X\mapsto gXg^*$
  of $G=GL_m(\mathbb F)$ is transitive on $\Omega$ with stabilizer $K$
  at $I$. Thus $G/K\simeq\Omega$ via $gK\mapsto gg^*$. The invariant
  metric at $X$ is
  $\mathrm{tr}(X^{-1}UX^{-1}W)$ on tangent vectors $U,W$.
  Inversion is the symmetry at $I$. The geodesic from $X$ to $Y$ is
  $X^{1/2}(X^{-1/2}YX^{-1/2})^tX^{1/2}$, $0\le t\le1$.

* **1.4. Jordan formulation.** With $X\circ Y=(XY+YX)/2$, $V$ is a
  Euclidean Jordan algebra. Its quadratic representation
  $P(X)=2L_X^2-L_{X^2}$, where $L_XY=X\circ Y$, satisfies
  $P(X)Y=XYX$ and $\Delta(P(X)Y)=\Delta(X)^2\Delta(Y)$.
  The cone is the interior of the set of squares. In a simple Euclidean
  Jordan algebra the corresponding cone is homogeneous and self-dual,
  and conversely every irreducible symmetric cone arises this way.
  Rank replaces matrix size and the common dimension of the off-diagonal
  Peirce spaces replaces $d$.

* **1.5. Product arguments.** For $X\ge0$, $Y\in V$, a spectral function
  $f(XY)$ means $f(X^{1/2}YX^{1/2})$. If both factors are nonnegative
  this also equals $f(Y^{1/2}XY^{1/2})$. Thus $\Delta(I-XY)$ in an
  integral can be read as $\Delta(I-X^{1/2}YX^{1/2})$. A polynomial
  identity on the open cone extends to $V$ wherever its two sides are
  polynomial in the entries.

* **1.6. Generalized powers.** Let $\Delta_j$ be the determinant of the
  leading $j$ by $j$ block. For $s\in\mathbb C^m$, $s_{m+1}=0$, put
  $$
  \Delta_s(X)=\prod_{j=1}^m\Delta_j(X)^{s_j-s_{j+1}}.
  $$
  Positive bases use the real logarithm. Every $X>0$ has a unique
  decomposition $TT^*$ with $T$ lower triangular and $t_{ii}>0$.
  Then $\Delta_s(X)=\prod_i t_{ii}^{2s_i}$ and
  $\Delta_s(TYT^*)=\Delta_s(TT^*)\Delta_s(Y)$ for $Y>0$.
  A scalar added to a vector is added to every coordinate.

## 2. Integration on matrix spaces

* **2.1. Measures and Jacobians.** Use the product $dX$ of the independent
  real coordinates on and below the diagonal. Under congruence by $g\in G$
  the absolute Jacobian is $\Delta(gg^*)^h$, and
  $\Delta(gXg^*)=\Delta(gg^*)\Delta(X)$. Under inversion on $\Omega$
  the Jacobian is $\Delta(X)^{-2h}$. Hence
  $d_*X=\Delta(X)^{-h}dX$ is invariant under both operations.
  Euclidean volume for the trace pairing is $2^{(n-m)/2}dX$.

* **2.2. Triangular coordinates.** In the decomposition of 1.6,
  $$
  dX=2^m\prod_{i=1}^m t_{ii}^{1+d(m-i)}\,dT,
  $$
  where $dT$ is the product over the positive real diagonal and all
  real components below it. In particular integration against
  $\mathrm{etr}(-X)\Delta_s(X)d_*X$ separates into ordinary gamma
  integrals and Gaussian integrals.

* **2.3. Spectral integration.** All compact group and compact homogeneous
  space averages use invariant probability measure. Put
  $D(x)=\prod_{i<j}(x_i-x_j)$ and $[x]=\mathrm{diag}(x_1,\ldots,x_m)$.
  For integrable $f$ on $V$,
  $$
  \int_V f(X)dX=c_m\int_{\mathbb R^m}|D(x)|^d
     \int_K f(k[x]k^*)\,dk\,dx,\qquad
  c_m=\pi^{(n-m)/2}\prod_{j=1}^m
       \frac{\Gamma(1+\theta)}{\Gamma(1+j\theta)}.
  $$
  For decreasing eigenvalues multiply $c_m$ by $m!$ and restrict to that
  chamber. For $\Omega$ take all $x_i>0$.

* **2.4. Logarithmic coordinates.** With $x_i=e^{u_i}$ the radial part
  of $d_*X$ on the full $\mathbb R^m$ is
  $c_m\prod_{i<j}|2\sinh((u_i-u_j)/2)|^d\,du$.
  The simultaneous translation of all $u_i$ corresponds to dilation
  of the matrix. The hyperplane $\sum u_i=0$ describes determinant one.

* **2.5. Stiefel and Grassmann spaces.** For $l\ge m$ the frames
  $Q\in\mathbb F^{l\times m}$ with $Q^*Q=I$ form
  $U_l(\mathbb F)/U_{l-m}(\mathbb F)$. Quotienting also by the right
  action of $K$ gives the Grassmannian, realized by the projections
  $QQ^*$. Almost every rectangular matrix $A$ has the unique polar
  decomposition $A=QX^{1/2}$ with $X=A^*A>0$. For product volume,
  $$
  dA=\frac{\pi^{dlm/2}}{\Gamma_m(l\theta)}
       \Delta(X)^{l\theta-h}dX\,dQ,
  $$
  with $\Gamma_m$ as in 3.1.

## 3. Gamma, beta and Riesz integrals

* **3.1. Gamma function of the cone.** For $\Re s_j>\theta(j-1)$,
  $$
  \Gamma_m(s)=\int_\Omega \mathrm{etr}(-X)\Delta_s(X)d_*X
    =\pi^{(n-m)/2}\prod_{j=1}^m\Gamma(s_j-\theta(j-1)).
  $$
  These inequalities are necessary for absolute convergence. The product
  gives meromorphic continuation. Write $\Gamma_m(a)$ for the constant
  vector $s_j=a$. Then $\Re a>r$ is the integral range and
  $\Gamma_m(a+1)/\Gamma_m(a)=\prod_{j=1}^m(a-\theta(j-1))$.

* **3.2. Beta integral of the first kind.** For $\Re a,\Re b>r$,
  $$
  B_m(a,b)=\int_{0<U<I}\Delta(U)^{a-h}\Delta(I-U)^{b-h}dU
   =\frac{\Gamma_m(a)\Gamma_m(b)}{\Gamma_m(a+b)}.
  $$
  Replacing $I$ by $X>0$ in the domain and integrand multiplies the
  answer by $\Delta(X)^{a+b-h}$.

* **3.3. Beta integral of the second kind.** In the same range,
  $$
  \int_\Omega\Delta(T)^{a-h}\Delta(I+T)^{-a-b}dT=B_m(a,b).
  $$
  The substitutions $T=U(I-U)^{-1}$ and $U=T(I+T)^{-1}$ exchange
  the two beta integrals. The forward Jacobian is $\Delta(I-U)^{-2h}$.

* **3.4. Dirichlet integral.** Let $U_1,\ldots,U_k>0$ have sum less
  than $I$, and set $U_{k+1}=I-\sum_{i=1}^kU_i$. For $\Re a_i>r$,
  $$
  \int\prod_{i=1}^{k+1}\Delta(U_i)^{a_i-h}\,dU_1\cdots dU_k
  =\frac{\prod_i\Gamma_m(a_i)}{\Gamma_m(\sum_i a_i)}.
  $$

* **3.5. Determinant differential operator.** Let $\Delta(\partial)$
  be the constant-coefficient operator with symbol $\Delta$ for the trace
  pairing, so its value on $\exp\langle X,Y\rangle$ is
  $\Delta(Y)\exp\langle X,Y\rangle$. On $\Omega$,
  $$
  \Delta(\partial)\Delta(X)^s
   =\prod_{j=0}^{m-1}(s+j\theta)\,\Delta(X)^{s-1}.
  $$
  In real symmetric coordinates the off-diagonal entries of the gradient
  are half the corresponding coordinate derivatives.

* **3.6. Riesz distributions.** For $\Re a>r$ put
  $R_a(dX)=\mathbf1_\Omega(X)\Delta(X)^{a-h}dX/\Gamma_m(a)$.
  This family extends to an entire distribution-valued function of $a$
  supported in $\overline\Omega$. It satisfies
  $$
  R_0=\delta_0,\qquad R_a*R_b=R_{a+b},\qquad
  \Delta(\partial)R_a=R_{a-1}.
  $$
  Convolution here uses addition in $V$.

* **3.7. Positivity and rank.** For real $a$, $R_a$ is a positive
  measure exactly for
  $a\in\{0,\theta,\ldots,(m-1)\theta\}\cup(r,\infty)$.
  For $a=j\theta$, $0\le j<m$, it is concentrated on matrices of rank
  $j$, with closed support the nonnegative matrices of rank at most $j$.
  The measure $\mathrm{etr}(-X)R_a(dX)$ has total mass one throughout
  this set.

## 4. Laplace transforms and fractional integration

* **4.1. Tube domain.** For $Z=S+iT$, $S,T\in V$, $S>0$, set
  $$
  \mathcal Lf(Z)=\int_\Omega e^{-\langle Z,X\rangle}f(X)dX.
  $$
  If absolutely convergent at every $S>0$, the transform is holomorphic
  on this tube and determines $f$ up to null sets. The polynomial
  $\Delta(Z)$ has no zero there. Its logarithm is the holomorphic
  continuation of the real logarithm from $\Omega$.

* **4.2. Inversion.** Extend $f$ by zero off $\Omega$. If
  $e^{-\langle S,\cdot\rangle}f$ and $T\mapsto\mathcal Lf(S+iT)$
  are integrable for a fixed $S>0$, then at continuity points in $\Omega$
  $$
  f(X)=\frac{2^{n-m}}{(2\pi)^n}\int_V
     e^{\langle S+iT,X\rangle}\mathcal Lf(S+iT)\,dT.
  $$
  The power of two accounts for the off-diagonal coordinates of 2.1.

* **4.3. Powers under the transform.** For $S>0$ and $s$ in 3.1,
  $$
  \int_\Omega\mathrm{etr}(-SX)\Delta_s(X)d_*X
     =\Gamma_m(s)\Delta_s(S^{-1}).
  $$
  For a scalar exponent this gives $\mathcal LR_a(Z)=\Delta(Z)^{-a}$
  on the tube, also by distributional continuation. For a vector exponent
  the leading minors of $S^{-1}$ involve the trailing minors of $S$.

* **4.4. Cone convolution.** For functions supported on the cone put
  $(f*g)(X)=\int_{0<Y<X} f(X-Y)g(Y)dY$. If both transforms converge
  absolutely at $S$, the convolution exists almost everywhere and
  $\mathcal L(f*g)(S+iT)=\mathcal Lf(S+iT)\mathcal Lg(S+iT)$.

* **4.5. Riemann–Liouville integral.** For $\Re a>r$ and smooth $f$
  compactly supported in $\Omega$, define
  $$
  I^af(X)=\frac1{\Gamma_m(a)}\int_{0<Y<X}\Delta(X-Y)^{a-h}f(Y)dY.
  $$
  Its Laplace multiplier is $\Delta(Z)^{-a}$. The integrals satisfy
  $I^a I^b=I^{a+b}$ for $\Re a,\Re b>r$. Distributionally,
  $I^af=R_a*f$ extends these identities and $I^0f=f$.

* **4.6. Kober integrals.** For $\Re a>r$ define, where absolutely
  convergent,
  $$
  \begin{aligned}
  K^+_{u,a}f(X)&=\frac{\Delta(X)^{-u-a}}{\Gamma_m(a)}
     \int_{0<Y<X}\Delta(Y)^u\Delta(X-Y)^{a-h}f(Y)dY,\\
  K^-_{u,a}f(X)&=\frac{\Delta(X)^u}{\Gamma_m(a)}
     \int_{Y>X}\Delta(Y)^{-u-a}\Delta(Y-X)^{a-h}f(Y)dY.
  \end{aligned}
  $$
  On $f(Y)=\Delta(Y)^s$ the outputs are multiples of $\Delta(X)^s$.
  The multipliers are $\Gamma_m(v)/\Gamma_m(v+a)$ with
  $v=u+s+h$ for $K^+$ and $v=u-s$ for $K^-$, provided $\Re v>r$.

## 5. Spherical functions and zonal polynomials

* **5.1. Spherical mean.** For $s\in\mathbb C^m$ put
  $\phi_s(X)=\int_K\Delta_s(kXk^*)dk$ on $\Omega$. Then
  $\phi_s(I)=1$, $\phi_{s+a}(X)=\Delta(X)^a\phi_s(X)$ and
  $$
  \int_K\phi_s(X^{1/2}kYk^*X^{1/2})dk=\phi_s(X)\phi_s(Y).
  $$
  These functions are joint eigenfunctions of the $G$-invariant
  differential operators on $\Omega$. The spectral parameter with
  permutation symmetry is $s-\rho$, where
  $\rho_j=\theta(j-(m+1)/2)$.

* **5.2. Spherical transform.** For continuous compactly supported
  $K$-invariant $f$ on $\Omega$ set
  $\widehat f(s)=\int_\Omega f(X)\phi_s(X)d_*X$.
  The multiplicative convolution
  $$
  (f\star g)(X)=\int_\Omega f(Y)g(Y^{-1/2}XY^{-1/2})d_*Y
  $$
  of two such functions is commutative and
  $\widehat{f\star g}(s)=\widehat f(s)\widehat g(s)$.
  On the scalar line $s=(a,\ldots,a)$ this transform integrates
  against $\Delta(X)^a$. By 4.3 the transform of
  $\mathrm{etr}(-X)\Delta(X)^b$ is $\Gamma_m(s+b)$ in the range of 3.1.

* **5.3. Partitions.** A partition $\kappa$ of $k$ with at most $m$
  parts is $\kappa_1\ge\cdots\ge\kappa_m\ge0$ integral with
  $|\kappa|=\sum_i\kappa_i=k$. Zero parts may be suppressed.
  Write $\mu\subseteq\kappa$ for componentwise inequality. For equal
  weights write $\mu\preceq\kappa$ if each initial sum for $\mu$ is
  at most the corresponding sum for $\kappa$.

* **5.4. Spherical polynomials.** For a partition the exponents in 1.6
  are nonnegative integers. The average $\Phi_\kappa=\phi_\kappa$
  extends to a homogeneous polynomial of degree $k$ on $V$.
  The $\Phi_\kappa$ of weight $k$ form a basis for the invariant
  homogeneous polynomials of degree $k$. The space generated by the
  translates $X\mapsto\Delta_\kappa(gXg^*)$ has a one-dimensional
  $K$-fixed subspace spanned by $\Phi_\kappa$.

* **5.5. Zonal normalization.** Choose the multiples $C_\kappa$ of
  $\Phi_\kappa$ by
  $$
  \sum_{|\kappa|=k} C_\kappa(X)=(\mathrm{tr}\,X)^k,\qquad
  \Phi_\kappa(X)=C_\kappa(X)/C_\kappa(I).
  $$
  In particular $C_0=1$, $C_{(1)}=\mathrm{tr}$ and
  $C_\kappa(I)>0$. For $X\ge0$, $C_\kappa(X)\ge0$, with vanishing
  exactly when the number of positive parts exceeds $\mathrm{rank}\,X$.

* **5.6. Jack parameter and eigenoperator.** Set $\alpha=1/\theta$.
  As a symmetric polynomial in $x$, $C_\kappa$ is a multiple of the
  monic Jack polynomial $P_\kappa^{(\alpha)}$. The latter has leading
  monomial symmetric function $m_\kappa$ (sum over distinct permutations)
  and lower terms $m_\mu$ with $\mu\prec\kappa$. It is an eigenfunction of
  $$
  \mathcal D=\sum_i x_i^2\partial_i^2+
     2\theta\sum_{i\ne j}\frac{x_i^2}{x_i-x_j}\partial_i
  $$
  with eigenvalue $\sum_i\kappa_i(\kappa_i-1+2\theta(m-i))$.
  Triangularity and this equation specify $P_\kappa^{(\alpha)}$ for
  every $\alpha>0$. The classical parameters are $2,1,1/2$ respectively.

* **5.7. Generalized factorials.** Write $(a)_j=\prod_{t=0}^{j-1}(a+t)$,
  with the empty product one. Then
  $$
  (a)_\kappa=\prod_{i=1}^m(a-(i-1)\theta)_{\kappa_i}
    =\frac{\Gamma_m(a+\kappa)}{\Gamma_m(a)}
  $$
  wherever the gamma factors are finite. The polynomial product defines
  the value at exceptional parameters. Adding one box in row $i$
  multiplies it by $a+\kappa_i-(i-1)\theta$.

* **5.8. Hook products.** For a box $(i,j)$ of $\kappa$ let
  $A=\kappa_i-j$ and $L=\#\{t>i:\kappa_t\ge j\}$. Define
  $H_\kappa=\prod(\alpha A+L+1)$ and
  $H'_\kappa=\prod(\alpha(A+1)+L)$ over all boxes. Then
  $$
  C_\kappa=\frac{\alpha^k k!}{H'_\kappa}P_\kappa^{(\alpha)},\qquad
  C_\kappa(I)=\frac{\alpha^{2k} k!(m/\alpha)_\kappa}
                        {H_\kappa H'_\kappa}.
  $$
  These formulas and 5.5 give the trace normalization also for arbitrary
  positive Jack parameter.

## 6. Polynomial identities and integral formulas

* **6.1. Degree two.** For $p_j=\mathrm{tr}(X^j)$,
  $$
  C_{(2)}(X)=\frac{p_1^2+\alpha p_2}{1+\alpha},\qquad
  C_{(1,1)}(X)=\frac{\alpha(p_1^2-p_2)}{1+\alpha}.
  $$
  The second term is zero in size one. In the real case the coefficients
  of $p_2$ are $2/3$ and $-2/3$.

* **6.2. Averaging a product.** For $X,Y\ge0$,
  $$
  \int_K C_\kappa(XkYk^*)dk
       =\frac{C_\kappa(X)C_\kappa(Y)}{C_\kappa(I)}.
  $$
  In degree one this gives
  $\int_K\mathrm{tr}(XkYk^*)dk=\mathrm{tr}(X)\mathrm{tr}(Y)/m$.

* **6.3. Generalized binomial coefficients.** Define
  $\binom{\kappa}{\mu}$ by translation,
  $$
  \Phi_\kappa(I+X)=\sum_{\mu\subseteq\kappa}
       \binom{\kappa}{\mu}\Phi_\mu(X).
  $$
  The coefficients at $0$ and $\kappa$ equal one, and their sum over
  $|\mu|=j$ is $\binom{k}{j}$. Translation by $tI$ inserts a factor
  $t^{k-|\mu|}$ in each term.

* **6.4. Exponential and binomial expansions.** For $X\in V$,
  $$
  \mathrm{etr}(X)=\sum_\kappa\frac{C_\kappa(X)}{|\kappa|!}.
  $$
  For $\|X\|=\max_i|x_i|<1$ and $a\in\mathbb C$,
  $$
  \Delta(I-X)^{-a}=\sum_\kappa(a)_\kappa
         \frac{C_\kappa(X)}{|\kappa|!}.
  $$
  Both sums are grouped by total degree. When $a=-N$ is a nonpositive
  integer the second identity is polynomial and holds for all $X$.

* **6.5. Laplace integral of a zonal polynomial.** For $S>0$, $Y\ge0$,
  $\Re a>r$,
  $$
  \int_\Omega\mathrm{etr}(-SX)\Delta(X)^{a-h}C_\kappa(XY)dX
  =\Gamma_m(a)(a)_\kappa\Delta(S)^{-a}C_\kappa(S^{-1}Y).
  $$

* **6.6. Beta integral of a zonal polynomial.** Write
  $d\beta_{a,b}(U)=\Delta(U)^{a-h}\Delta(I-U)^{b-h}dU/B_m(a,b)$ on
  $0<U<I$ for $\Re a,\Re b>r$. For $Y\in V$,
  $$
  \int C_\kappa(UY)d\beta_{a,b}(U)
       =\frac{(a)_\kappa}{(a+b)_\kappa} C_\kappa(Y).
  $$
  In particular integration against this kernel acts diagonally on
  the invariant polynomials.

## 7. Hypergeometric series

* **7.1. Parameters.** For lists $A=(a_1,\ldots,a_p)$,
  $B=(b_1,\ldots,b_q)$ write
  $w_\kappa(A;B)=\prod_i(a_i)_\kappa/\prod_j(b_j)_\kappa$.
  Throughout the series formulas require admissible lower parameters,
  meaning $b_j-(i-1)\theta\notin\{0,-1,-2,\ldots\}$ for every $j$ and
  $1\le i\le m$. Empty lists are allowed. A common admissible parameter
  can be cancelled. Values at poles require a separate limiting or
  regularization prescription.

* **7.2. One argument.** Define
  $$
  {}_pF_q(A;B;X)=\sum_{k\ge0}\frac1{k!}
    \sum_{|\kappa|=k}w_\kappa(A;B)C_\kappa(X).
  $$
  Outside the convergence domain the series is understood formally.
  The constant term is one and the linear term is
  $(\prod a_i/\prod b_j)\mathrm{tr}\,X$.
  The cases $\,{}_0F_0$ and $\,{}_1F_0$ give the exponential and binomial
  functions of 6.4. The eigenvalues can also be complex.

* **7.3. Two arguments.** Define
  $$
  {}_pF_q(A;B;X,Y)=\sum_\kappa
  \frac{w_\kappa(A;B)}{|\kappa|!}
  \frac{C_\kappa(X)C_\kappa(Y)}{C_\kappa(I)}.
  $$
  This function is symmetric in $X,Y$. Taking $Y=tI$ gives the
  one-argument function at $tX$. For $X\ge0$, $Y\in V$, in the
  convergence regions of 7.4 it equals
  $\int_K{}_pF_q(A;B;XkYk^*)dk$.

* **7.4. Convergence.** For $p\le q$ both series converge absolutely
  and locally uniformly for all eigenvalues. For $p=q+1$ this holds
  for $\|X\|<1$ or $\|X\|\|Y\|<1$, respectively, using maximum
  absolute eigenvalue. With no nonpositive integral upper parameter,
  the one-row terms on a nonzero positive semidefinite argument grow
  without bound for $p>q+1$, and for $p=q+1$ if $\|X\|>1$.
  Boundary values need separate conditions.

* **7.5. Termination and rank reduction.** An upper parameter $-N$,
  $N\in\mathbb Z_{\ge0}$, restricts the sum to $\kappa_1\le N$,
  hence total degree at most $mN$ in each argument. An upper
  parameter $j\theta$, $0\le j<m$, restricts the length to at most
  $j$. For a single argument $[x_1,\ldots,x_l,0,\ldots,0]$, $1\le l<m$,
  the result is the size $l$ function on the initial block with the
  same parameters. In particular a rank-one argument gives the ordinary
  scalar hypergeometric function at its nonzero eigenvalue.

* **7.6. Scalar multiples of the identity.** At $X=tI$ the coefficient
  of $t^k$ is $\sum_{|\kappa|=k}w_\kappa C_\kappa(I)/k!$.
  Thus $\,{}_1F_0(a;;tI)=(1-t)^{-ma}$ for $|t|<1$.
  In general all partitions contribute even though the eigenvalues
  coincide.

## 8. Integral transforms of the series

Here $(A,a)$ means adjoining $a$ to $A$. Integration changes the
parameters and transforms the argument at the same time.

* **8.1. Laplace recurrence.** Let $\Re a>r$, $S>0$, $Y\ge0$.
  For $p<q$, or $p=q$ and $Y<S$,
  $$
  \begin{aligned}
  &\frac1{\Gamma_m(a)}\int_\Omega \mathrm{etr}(-SX)
      \Delta(X)^{a-h}{}_pF_q(A;B;XY)dX\\
  &\qquad=\Delta(S)^{-a}{}_{p+1}F_q(A,a;B;S^{-1}Y).
  \end{aligned}
  $$
  In particular integrating $\mathrm{etr}(XY)$ gives
  $\Delta(S-Y)^{-a}$ with this normalization.

* **8.2. Beta recurrence.** For $\Re a,\Re b>r$, $Y\in V$,
  $$
  \int {}_pF_q(A;B;UY)d\beta_{a,b}(U)
   ={}_{p+1}F_{q+1}(A,a;B,a+b;Y)
  $$
  if $p\le q$, or $p=q+1$ and $\|Y\|<1$. For a terminating series
  both 8.1 and 8.2 hold without the restrictions on degree counts or
  argument size, keeping the integration hypotheses.

* **8.3. Two-argument Laplace recurrence.** For $\Re a>r$, $S>0$,
  $Y\ge0$, and either $p<q$ or $p=q$ with $\|S^{-1}\|\|Y\|<1$,
  $$
  \frac{\Delta(S)^a}{\Gamma_m(a)}
  \int_\Omega\mathrm{etr}(-SX)\Delta(X)^{a-h}
       {}_pF_q(A;B;X,Y)dX
    ={}_{p+1}F_q(A,a;B;S^{-1},Y).
  $$

* **8.4. Confluence.** As $t\to+\infty$,
  $$
  \begin{aligned}
  {}_{p+1}F_q(A,t;B;X/t)&\longrightarrow {}_pF_q(A;B;X)
      &&(p\le q),\\
  {}_pF_{q+1}(A;B,t;tX)&\longrightarrow {}_pF_q(A;B;X)
      &&(p\le q+1).
  \end{aligned}
  $$
  The limits are locally uniform in the open regions of 7.4 for the
  limiting function. At each partition the scaling cancels the leading
  power of $t$ in $(t)_\kappa$.

## 9. The Gauss function

* **9.1. Euler integral.** Let $F(a,b;c;X)={}_2F_1(a,b;c;X)$.
  For $\Re b,\Re(c-b)>r$,
  $$
  F(a,b;c;X)=\int\Delta(I-UX)^{-a}d\beta_{b,c-b}(U).
  $$
  This agrees with the series on $\|X\|<1$ and continues it to $X<I$.
  On the complex tube $\Re X<I$ use the logarithm from 4.1 on
  $I-U^{1/2}XU^{1/2}$.

* **9.2. Gauss summation.** If $\Re b,\Re(c-b)>r$ and
  $\Re(c-a-b)>r$, then
  $$
  F(a,b;c;I)=\frac{\Gamma_m(c)\Gamma_m(c-a-b)}
                  {\Gamma_m(c-a)\Gamma_m(c-b)}.
  $$
  This is the limit from $X=tI$ as $t\uparrow1$. For real $a,b>r$,
  $c-b>r$, the excess condition is also necessary for finiteness.

* **9.3. Pfaff and Euler transformations.** For $X<I$ with the
  continuation from zero and admissible $c$,
  $$
  \begin{aligned}
  F(a,b;c;X)&=\Delta(I-X)^{-a}
        F(a,c-b;c;-X(I-X)^{-1}),\\
  F(a,b;c;X)&=\Delta(I-X)^{c-a-b}F(c-a,c-b;c;X).
  \end{aligned}
  $$
  Interchanging $a,b$ gives the second Pfaff form.

* **9.4. Terminating summation.** For integral $N\ge0$ and admissible $c$,
  $$
  F(-N,b;c;I)=\frac{(c-b)_{(N,\ldots,N)}}{(c)_{(N,\ldots,N)}}.
  $$
  This identity of rational functions in the parameters does not require
  the beta integral inequalities.

* **9.5. Differential system.** Write $f(x)=F(a,b;c;[x])$,
  $f_i=\partial_i f$, $f_{ii}=\partial_i^2 f$. For each $i$,
  $$
  x_i(1-x_i)f_{ii}
   +[c-r-(a+b+1-r)x_i]f_i
   +\theta\sum_{j\ne i}
    \frac{x_i(1-x_i)f_i-x_j(1-x_j)f_j}{x_i-x_j}
    =ab f .
  $$
  The equations characterize the symmetric analytic germ with $f(0)=1$
  for admissible $c$. The quotients are stated at distinct eigenvalues
  and extend by symmetry and analyticity at collisions.

## 10. Confluent functions

* **10.1. First kind.** Write $M(a;c;X)={}_1F_1(a;c;X)$.
  For $\Re a,\Re(c-a)>r$,
  $$
  M(a;c;X)=\int\mathrm{etr}(UX)d\beta_{a,c-a}(U).
  $$
  The function is entire in the eigenvalues. Kummer's transformation
  $M(a;c;X)=\mathrm{etr}(X)M(c-a;c;-X)$ holds for every admissible $c$.

* **10.2. Confluent system.** The limit
  $F(a,t;c;X/t)\to M(a;c;X)$ gives the equations for
  $f(x)=M(a;c;[x])$,
  $$
  x_i f_{ii}+(c-r-x_i)f_i+
       \theta\sum_{j\ne i}\frac{x_i f_i-x_j f_j}{x_i-x_j}=a f.
  $$
  The symmetric analytic solution normalized at zero is unique for
  admissible $c$, with the convention of 9.5 at collisions.

* **10.3. Second kind.** For $\Re a>r$, $c\in\mathbb C$, $X>0$, put
  $$
  \Psi(a;c;X)=\frac1{\Gamma_m(a)}
    \int_\Omega\mathrm{etr}(-XT)\Delta(T)^{a-h}
                     \Delta(I+T)^{c-a-h}dT.
  $$
  It satisfies the differential equations of 10.2 on the positive
  chamber. For $m=1$ it is Tricomi's $U(a,c,x)$.
  If also $\Re(h-c)>r$, the integral at zero gives
  $\Psi(a;c;0)=\Gamma_m(h-c)/\Gamma_m(a+h-c)$.

* **10.4. Second-kind transformation.** For $X>0$,
  $\Re a,\Re(a+h-c)>r$,
  $$
  \Psi(a;c;X)=\Delta(X)^{h-c}\Psi(a+h-c;2h-c;X).
  $$
  In particular $\Psi(a;a+h;X)=\Delta(X)^{-a}$ directly from
  10.3 for $\Re a>r$.

* **10.5. Laplace pair.** For $S>0$, $Y\ge0$, $Y<S$, $\Re b>r$,
  $$
  \int_\Omega\mathrm{etr}(-SX)\Delta(X)^{b-h}M(a;c;XY)dX
     =\Gamma_m(b)\Delta(S)^{-b}F(a,b;c;S^{-1}Y).
  $$
  Thus the two upper parameters of the Gauss function play
  interchangeable roles as the confluent parameter and the Laplace weight.

## 11. Bessel functions and matrix convolutions

* **11.1. First kind.** For admissible $b$ put
  $$
  \mathcal J_b(X)={}_0F_1(;b;-X),\qquad
  \mathcal I_b(X)=\mathcal J_b(-X).
  $$
  The order convention of Herz for real matrices gives
  $A_\nu(X)=\mathcal J_{\nu+h}(X)/\Gamma_m(\nu+h)$.
  For $m=1$, $x>0$,
  $\mathcal J_b(x)=\Gamma(b)x^{(1-b)/2}J_{b-1}(2\sqrt{x})$,
  with $I_{b-1}$ in place of $J_{b-1}$ for $\mathcal I_b$.

* **11.2. Bessel system.** The limit $M(t;b;-X/t)\to\mathcal J_b(X)$
  gives, for $f(x)=\mathcal J_b([x])$,
  $$
  x_i f_{ii}+(b-r)f_i+
       \theta\sum_{j\ne i}\frac{x_i f_i-x_j f_j}{x_i-x_j}=-f .
  $$
  For $\mathcal I_b$ the right side is $f$. Both solutions are
  symmetric, entire in the eigenvalues and one at zero.

* **11.3. Laplace characterization.** For $\Re b>r$, $S>0$, $Y\ge0$,
  $$
  \int_\Omega\mathrm{etr}(-SX)\mathcal J_b(XY)R_b(dX)
       =\Delta(S)^{-b}\mathrm{etr}(-S^{-1}Y).
  $$
  For $\mathcal I_b$ the sign in the last exponential is positive.
  The identity determines the continuous kernel as a function of $X$.

* **11.4. Sonine integral.** For $\Re b,\Re u>r$ and $Y\ge0$,
  $$
  \mathcal J_{b+u}(Y)=\int\mathcal J_b(UY)d\beta_{b,u}(U).
  $$
  In particular for real $b,u>r$ this is a probability average.
  The same formula holds for the modified function.

* **11.5. Stiefel integral.** With $Q$ as in 2.5 and
  $A\in\mathbb F^{l\times m}$,
  $$
  \int e^{i\langle A,Q\rangle}dQ=\mathcal J_{l\theta}(A^*A/4),
  \qquad
  \int e^{\langle A,Q\rangle}dQ=\mathcal I_{l\theta}(A^*A/4),
  $$
  where $\langle A,Q\rangle=\Re\mathrm{Tr}(A^*Q)$.
  In particular $|\mathcal J_{l\theta}(X)|\le1$ for $X\ge0$.

* **11.6. Product formula.** Put $\eta=d(m-\tfrac12)+1$.
  For real $b>\eta-1$ let $d\mu_b(V)$ be probability measure
  proportional to $\Delta(I-V^*V)^{b-\eta}dV$ on the matrix ball
  $V^*V<I$ in $\mathbb F^{m\times m}$. For $R,S\ge0$,
  $$
  \mathcal J_b(R^2)\mathcal J_b(S^2)
  =\int\mathcal J_b(R^2+S^2+RVS+SV^*R)d\mu_b(V).
  $$

* **11.7. Bessel convolution.** In 11.6 the law of
  $(R^2+S^2+RVS+SV^*R)^{1/2}$ defines the convolution of point
  masses at $R,S$. It extends by integration to an associative,
  commutative probability convolution on $\overline\Omega$ with identity
  $\delta_0$. Its bounded characters are
  $R\mapsto\mathcal J_b(RT^2R/4)$, $T\ge0$. Averaging over conjugacy
  classes gives a convolution on ordered nonnegative eigenvalues, with
  characters of Dunkl–Bessel type for the root system $B_m$. The
  multiplicities for the short and long roots are $b-r-1/2$ and
  $\theta$, respectively.

* **11.8. Second kind.** Use the following normalization of the cone
  $K$-Bessel integral for $X>0$, $\nu\in\mathbb C$,
  $$
  \mathcal K_\nu(X)=\int_\Omega
      \mathrm{etr}(-T-XT^{-1})\Delta(T)^\nu d_*T.
  $$
  It is entire in $\nu$ and satisfies
  $\mathcal K_\nu(X)=\Delta(X)^\nu\mathcal K_{-\nu}(X)$.
  For size one this is $2x^{\nu/2}K_\nu(2\sqrt x)$.

* **11.9. Two scales and Mellin integral.** For $A,B>0$,
  $$
  \int_\Omega\mathrm{etr}(-AT-BT^{-1})\Delta(T)^\nu d_*T
    =\Delta(A)^{-\nu}\mathcal K_\nu(AB).
  $$
  For $\Re s,\Re(s+\nu)>r$,
  $$
  \int_\Omega\mathcal K_\nu(X)\Delta(X)^s d_*X
     =\Gamma_m(s)\Gamma_m(s+\nu).
  $$

## 12. Hankel transforms and Laguerre polynomials

* **12.1. Hankel transform.** For real $b>2r+1$ and continuous
  compactly supported $f$ on $\Omega$ put
  $$
  \mathcal H_b f(Y)=\int_\Omega\mathcal J_b(XY)f(X)R_b(dX).
  $$
  It extends to a unitary involution on $L^2(\Omega,R_b)$.
  The kernel is symmetric and 11.3 gives
  for $f_S(X)=\mathrm{etr}(-SX)$ with $S>0$,
  $$
  (\mathcal H_b f_S)(Y)=\Delta(S)^{-b}\mathrm{etr}(-S^{-1}Y).
  $$

* **12.2. Rectangular Fourier transform.** Let $l\ge m$, $b=l\theta$.
  For $F(A)=f(A^*A)$ integrable on $\mathbb F^{l\times m}$,
  $$
  \int F(A)e^{-i\langle A,B\rangle}dA
    =\pi^{dlm/2}\int_\Omega f(X)
          \mathcal J_b(XB^*B/4)R_b(dX).
  $$
  This formula also defines the radial transform at the discrete
  indices below the sufficient bound in 12.1.

* **12.3. Laguerre polynomials.** For real $b>r$ define
  $$
  L_\kappa^b(X)=(b)_\kappa
      \sum_{\mu\subseteq\kappa}\binom{\kappa}{\mu}
      \frac{(-1)^{|\mu|}\Phi_\mu(X)}{(b)_\mu}.
  $$
  The leading homogeneous part is $(-1)^{|\kappa|}\Phi_\kappa(X)$,
  and $L_\kappa^b(0)=(b)_\kappa$. In size one this is
  $k!L_k^{(b-1)}(x)$ in the classical Laguerre convention.

* **12.4. Laplace image.** For $b>r$, $S>0$,
  $$
  \int_\Omega\mathrm{etr}(-SX)L_\kappa^b(X)R_b(dX)
      =(b)_\kappa\Delta(S)^{-b}\Phi_\kappa(I-S^{-1}).
  $$
  In particular all positive-degree polynomials have mean zero for
  the gamma probability measure $\mathrm{etr}(-X)R_b(dX)$.

* **12.5. Orthogonality.** For real $b>r$,
  $$
  \int_\Omega L_\kappa^b(X)L_\lambda^b(X)
     \mathrm{etr}(-X)R_b(dX)
    =\mathbf1_{\kappa=\lambda}\frac{|\kappa|!(b)_\kappa}{C_\kappa(I)}.
  $$
  The polynomials form an orthogonal basis of the invariant subspace of
  the corresponding $L^2$ space.

* **12.6. Hankel eigenfunctions.** For $b>2r+1$ put
  $\ell_\kappa^b(X)=\mathrm{etr}(-X)L_\kappa^b(2X)$.
  These form an orthogonal basis of the $K$-invariant part of
  $L^2(\Omega,R_b)$ and
  $\mathcal H_b\ell_\kappa^b=(-1)^{|\kappa|}\ell_\kappa^b$.

* **12.7. Rectangular partitions.** For $\kappa=(N,\ldots,N)$,
  $N\ge0$ integral, $\Phi_\kappa(X)=\Delta(X)^N$ and
  $$
  L_\kappa^b(X)=(b)_\kappa M(-N;b;X).
  $$
  This is the terminating confluent series of total degree $mN$.

## 13. Unitary integrals and determinants

Here $\mathbb F=\mathbb C$, so $\alpha=1$ and $\theta=1$.
The Vandermonde $D$ has the orientation fixed in 2.3.

* **13.1. Schur polynomials.** With $H_\kappa$ the ordinary hook
  product, $C_\kappa=|\kappa|!s_\kappa/H_\kappa$, where
  $$
  s_\kappa(x)=\frac{\det[x_i^{\kappa_j+m-j}]_{i,j=1}^m}{D(x)},
  \qquad s_\kappa(I)=\frac{(m)_\kappa}{H_\kappa}.
  $$
  The quotient extends polynomially at coincident eigenvalues.

* **13.2. Determinant of scalar functions.** For $p\le q$, or $p=q+1$
  with $\|X\|<1$,
  $$
  {}_pF_q(A;B;[x])=
    \frac{\det[x_i^{m-j}{}_pF_q(A-j+1;B-j+1;x_i)]_{i,j=1}^m}{D(x)}.
  $$
  The functions inside the determinant are scalar and each shift applies
  to every parameter in its list. At repeated eigenvalues take the
  continuous limit, equivalently confluent rows of derivatives in both
  numerator and Vandermonde determinant.

* **13.3. Harish-Chandra–Itzykson–Zuber integral.** For real spectra
  $x,y$ with distinct entries in each and $t\ne0$ real, put
  $M_0=m(m-1)/2$. Then
  $$
  \begin{aligned}
  \int_{U(m)}e^{t\,\mathrm{tr}([x]k[y]k^*)}dk
   &={}_0F_0(;;t[x],[y])\\
   &=\frac{\prod_{j=1}^{m-1}j!}{t^{M_0}}
     \frac{\det[e^{t x_i y_j}]}{D(x)D(y)}.
  \end{aligned}
  $$
  The integral gives the continuous extension to collisions and has
  value one at $t=0$.

* **13.4. Andréief identity.** On a measure space with measure $\mu$,
  suppose each $f_i g_j$ is integrable. Then
  $$
  \int\det[f_i(x_j)]\det[g_i(x_j)]\prod_{j=1}^m d\mu(x_j)
       =m!\det\left[\int f_i(x)g_j(x)d\mu(x)\right].
  $$
  In particular the integral of $D(x)^2$ against a product of identical
  positive measures is $m!$ times the determinant of their moment matrix
  of orders $i+j-2$, provided the moments through $2m-2$ exist.

## 14. Matrix distributions and latent roots

The scale in this section gives a standard gamma density with exponential
factor $\mathrm{etr}(-X)$. In the usual real Wishart convention with
covariance $\Sigma$ the scale below is $2\Sigma$.

* **14.1. Gamma and Wishart laws.** For $a>r$ real and $C>0$ the law
  $$
  dP_{a,C}(X)=\Delta(C)^{-a}\mathrm{etr}(-C^{-1}X)R_a(dX)
  $$
  has Laplace transform $\Delta(I+CS)^{-a}$ for $S\ge0$.
  If $A\in\mathbb F^{l\times m}$ has density proportional to
  $\mathrm{etr}(-A^*A)$, $C^{1/2}A^*AC^{1/2}$ has this law for
  $a=l\theta$. The formula with the singular measure of 3.7 covers
  $l<m$ as well.

* **14.2. Zonal moments.** For $X$ of law $P_{a,C}$ with $a>r$ and
  $Y\ge0$,
  $$
  \mathbb E C_\kappa(XY)=(a)_\kappa C_\kappa(CY),\qquad
  \mathbb E\Delta(X)^s=\Delta(C)^s\frac{\Gamma_m(a+s)}{\Gamma_m(a)}
  \quad(\Re(a+s)>r).
  $$
  In particular $\mathbb E X=aC$.

* **14.3. Noncentral law.** For $a>r$ and $H\ge0$ the probability law
  $$
  \mathrm{etr}(-X-H)\mathcal I_a(XH)R_a(dX)
  $$
  has Laplace transform
  $\Delta(I+S)^{-a}\mathrm{etr}(-H+H(I+S)^{-1})$ for $S\ge0$.
  In the rectangular model with $a=l\theta$, replacing $A$ by $A+B$
  in the Gram matrix at unit scale gives $H=B^*B$.

* **14.4. Beta law and independence.** Let $X,Y$ be independent with
  laws $P_{a,C},P_{b,C}$, $a,b>r$. Then $T=X+Y$ has law $P_{a+b,C}$
  and $T^{-1/2}XT^{-1/2}$ is independent of $T$ with law
  $d\beta_{a,b}$. At unit scale $Y^{-1/2}XY^{-1/2}$ has density
  $\Delta(U)^{a-h}\Delta(I+U)^{-a-b}/B_m(a,b)$ on $\Omega$.

* **14.5. Joint eigenvalue density.** For $a>r$ the unordered
  eigenvalues of $P_{a,C}$ in random uniform order have density on
  $(0,\infty)^m$
  $$
  \frac{c_m|D(x)|^d\prod_i x_i^{a-h}}{\Gamma_m(a)\Delta(C)^a}
     {}_0F_0(;;-[x],C^{-1}).
  $$
  At $C=I$ the last factor is $e^{-\sum_i x_i}$. For the beta law
  the corresponding density on $(0,1)^m$ is
  $c_m|D(x)|^d\prod_i x_i^{a-h}(1-x_i)^{b-h}/B_m(a,b)$.

* **14.6. Largest root.** For $X$ of law $P_{a,C}$ with $a>r$,
  and $T>0$,
  $$
  \Pr(X<T)=\frac{\Gamma_m(h)}{\Gamma_m(a+h)}
      \left(\frac{\Delta(T)}{\Delta(C)}\right)^a
      M(a;a+h;-T^{1/2}C^{-1}T^{1/2}).
  $$
  Taking $T=tI$, $t>0$, gives the distribution function of
  $\lambda_{\max}(X)$.

* **14.7. Normalizing integrals on frames and subspaces.** On the
  Stiefel space of 2.5 the density proportional to
  $e^{\langle A,Q\rangle}$ has normalizing integral
  $\mathcal I_{l\theta}(A^*A/4)$. On rank $m$ projections in
  $\mathbb F^l$ the normalizing integral of $\mathrm{etr}(BP)$ for
  Hermitian $B$ of size $l$ is the size $l$ function
  $\,{}_0F_0(;;B,P_0)$, $P_0=\mathrm{diag}(I_m,0_{l-m})$.
  The two formulas integrate respectively over frames and over their
  column spaces.

## 15. Evaluation and asymptotic formulas

* **15.1. Truncation by weight.** Keeping $|\kappa|\le N$ in 7.2
  gives the formal truncation through total degree $N$. When the series
  converges in a neighborhood of zero this is the Taylor polynomial of
  its sum. The number of partitions of weight $k$ used is the coefficient
  of $z^k$ in
  $\prod_{i=1}^m(1-z^i)^{-1}$. On adjoining a box to row $i$ the
  update of $w_\kappa$ multiplies it by
  $$
  \frac{\prod_{u=1}^p(a_u+\kappa_i-(i-1)\theta)}
       {\prod_{v=1}^q(b_v+\kappa_i-(i-1)\theta)}.
  $$
  This update needs no division by a possibly zero upper factorial.

* **15.2. Branching.** In expanding
  $P_\kappa^{(\alpha)}(x_1,\ldots,x_j)$ in Jack polynomials of
  $x_1,\ldots,x_{j-1}$, the terms are
  $P_\mu^{(\alpha)}(x_1,\ldots,x_{j-1})x_j^{|\kappa|-|\mu|}$
  times constants depending only on $\kappa,\mu,\alpha$.
  The indices interlace,
  $\kappa_i\ge\mu_i\ge\kappa_{i+1}$ for $1\le i<j$.
  Reusing these values for successive $j$ gives arithmetic cost linear
  in $m$ for fixed truncation and fixed parameter counts, given the
  eigenvalues. At $tI$ the hook evaluation in 5.8 avoids branching.

* **15.3. A truncation bound.** For $X\ge0$ and real $c-a,a>r$,
  let $M_N$ be the weight $N$ truncation of $M(a;c;X)$. Then
  $$
  0\le M(a;c;X)-M_N(a;c;X)
    \le e^{\mathrm{tr}\,X}\frac{(\mathrm{tr}\,X)^{N+1}}{(N+1)!}.
  $$
  Here the beta average in 10.1 samples scalar exponential arguments
  in $[0,\mathrm{tr}\,X]$.

* **15.4. Large positive argument.** For fixed $X>0$ and real
  $a,c-a>r$, as $t\to+\infty$,
  $$
  \begin{aligned}
  M(a;c;-tX)&\sim\frac{\Gamma_m(c)}{\Gamma_m(c-a)}\Delta(tX)^{-a},\\
  M(a;c;tX)&\sim\frac{\Gamma_m(c)}{\Gamma_m(a)}
         \mathrm{etr}(tX)\Delta(tX)^{a-c}.
  \end{aligned}
  $$
  The two limits describe concentration at opposite endpoints of the
  matrix interval in 10.1. Neither formula addresses a singular $X$.

* **15.5. Second-kind expansion.** For fixed $X>0$, real $a>r$,
  fixed real $c$, and $N\ge0$ integral,
  $$
  \Psi(a;c;tX)=\Delta(tX)^{-a}
  \left[\sum_{k=0}^N\frac{(-1)^k}{t^k k!}
    \sum_{|\kappa|=k}(a)_\kappa(a+h-c)_\kappa C_\kappa(X^{-1})
    +O(t^{-N-1})\right]
  $$
  as $t\to+\infty$. The coefficients form a formal $\,{}_2F_0$ series.
  In general this is an asymptotic expansion with no positive radius
  of convergence in $1/t$.

* **15.6. Calibrated Laplace approximation.** For real symmetric $X$
  and real $a,c-a>r$, let $u_i$ be the unique root in $(0,1)$ of
  $x_i u_i^2+(c-x_i)u_i-a=0$. Define
  $$
  L(X)=\frac{\prod_i e^{x_i u_i}u_i^a(1-u_i)^{c-a}}
   {\sqrt{\prod_{i\le j}
       [a(1-u_i)(1-u_j)+(c-a)u_i u_j]}}.
  $$
  The Butler–Wood approximation to $M(a;c;X)$ is $L(X)/L(0)$,
  with $u_i=a/c$ at zero. Calibration makes the value at zero exact.
  This finite-parameter approximation carries no uniform error assertion.

## Reference guide

The [bibliography](SFMAT-bib.md) gives publication details. Richards in
the NIST Digital Library of Mathematical Functions gives a compact account
of the real symmetric case, including [zonal polynomials](https://dlmf.nist.gov/35.4),
[Bessel functions](https://dlmf.nist.gov/35.5),
[confluent functions](https://dlmf.nist.gov/35.6),
[the Gauss function](https://dlmf.nist.gov/35.7) and
[general hypergeometric series](https://dlmf.nist.gov/35.8).
The printed pages below refer to the cited books and journals.
The formulas use the measures in 2.1 and the polynomial normalization in
5.5 throughout. The guide includes sources for the underlying identities
where an entry is a specialization, a change of variables or a consequence
of several formulas.

### 1–2. Geometry and integration

Helgason and Terras develop the symmetric-space description and invariant
operators. Gindikin treats the broader setting of homogeneous cones.
Faraut and Korányi give the Jordan algebra formulation and the polar and
triangular decompositions, pp. 103–113. Hua and the lectures of Faraut,
Kaneyuki, Korányi, Lu and Roos give the complex domain setting.
For matrix Jacobians see Mathai, *Jacobians of Matrix Transformations*,
and Mathai, Provost and Haubold. Herz, Lemma 1.4, p. 482, gives the real
rectangular decomposition. Chikuse treats the frame and subspace measures.

### 3–4. Cone integrals and transforms

Faraut and Korányi, pp. 123–131, treat generalized powers and gamma
integrals. Their treatment of Riesz integrals, pp. 131–136, leads to
Theorem VII.3.1, p. 137, for positivity. Herz, pp. 479–480, gives
Laplace inversion and convolution in real symmetric coordinates.
Mathai and Haubold's textbook and survey, Mathai's survey of functions of
matrix argument and his paper on gamma and beta integrals discuss
matrix-variate integration and fractional operators. For the complex
Kober integrals see Mathai (2014), pp. 312–313 and 317–318.

### 5–6. Spherical and zonal polynomials

Faraut and Korányi, pp. 221–236 and 242–244, treat the polynomial spaces,
spherical polynomials and expansions. Gross and Richards, Theorem 4.8,
p. 796, give the fixed vector construction. Takemura gives a systematic
account of zonal polynomials. Muirhead, Theorems 7.2.5, 7.2.7 and 7.2.10,
pp. 243, 248 and 254, gives the real forms of 6.2, 6.5 and 6.6.
For the beta integral over all three fields see Gross and Richards,
Corollary 5.10, p. 802. Koev and Edelman use the Jack hook products
in the computation of the series.

### 7–8. Hypergeometric series and recurrences

James treats the one- and two-argument functions in distribution theory.
Muirhead, pp. 258–261, gives the two series and their relation by
orthogonal averaging, in particular Theorem 7.3.3, p. 260. Compare
Gross and Richards, Theorem 6.3, p. 804, and Faraut and Korányi,
pp. 318–320, for convergence and integral recurrences. The restrictions
in 7.4 distinguish growth of one-row terms from termination and the
length restrictions in 7.5.

### 9–10. Gauss and confluent functions

Faraut and Korányi, pp. 329–331, give Euler integration, continuation
and transformations, and Theorem XV.3.13, p. 340, gives the radial
Gauss system. For real matrices see Muirhead, Theorems 7.5.5 and 7.5.6,
pp. 274 and 277. Herz treats confluence and the second solution.
Butler and Wood (2003) discuss the second-kind integral and its relation
to Bessel functions.

### 11–12. Bessel analysis and Laguerre polynomials

Herz develops the Fourier and Hankel interpretations. Faraut and Korányi,
pp. 320–329, treat Bessel functions and the radial differential equations.
Their Theorem XV.4.1, p. 341, gives the Hankel transform in the range
used in 12.1. Proposition XV.4.2 and Corollary XV.4.3, pp. 344–345,
give the Laguerre transform and eigenfunctions. Compare Muirhead,
pp. 281–285, for a different polynomial normalization. For second-kind
functions see Terras on positive matrices and Faraut and Korányi,
pp. 355–356. Rösler gives the product formula in Theorem 3.6, p. 762,
the convolution and its dual in Theorems 3.10 and 3.12, pp. 765 and 767,
and the spectral characters in Corollaries 4.6 and 4.7, p. 776.

### 13–14. Unitary integrals and distributions

Forrester, Proposition 11.6.1, p. 532, gives the unitary integral with
probability Haar measure. See also Mehta and Zinn-Justin and Zuber for
unitary integration and the character expansion. Gupta and Nagar treat
the distribution families. Constantine and James connect their noncentral
forms and latent roots with zonal expansions. For 14.3 compare Muirhead,
Theorem 10.3.2, p. 442, with the scale convention of section 14.
Chikuse gives the statistical setting of 14.7.

### 15. Computation and asymptotics

Koev and Edelman, Algorithms 4.1 and 4.2, pp. 839–840, distinguish the
scalar-matrix and general eigenvalue evaluations. The bound and expansions
in 15.3–15.5 use the integrals in 10.1 and 10.3. Butler and Wood (2002),
pp. 1161–1164, give calibration and the matrix saddle point used in 15.6.
Their 2003 paper treats the corresponding approximations for Bessel
functions and the second confluent function.
