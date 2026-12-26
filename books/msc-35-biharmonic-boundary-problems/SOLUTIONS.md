# 习题解答

## 第一章　夹持和 Navier 边界怎样进入能量问题

<div data-mb-solution="sol-biharmonic-01-explicit-coercivity" data-mb-for="biharmonic-01-explicit-coercivity">

**1.1** 如引理 1.1，沿第一坐标积分并用 Cauchy-Schwarz，得到 $\|w\|_2^2\le (2R)^2\|\partial_1 w\|_2^2$。先对 $w=\partial_1u,\partial_2u$ 使用此式并相加，再对 $w=u$ 使用它，有

$$
\|\nabla u\|_2^2\le4R^2\|D^2u\|_2^2,\qquad
\|u\|_2^2\le(2R)^4\|D^2u\|_2^2 .
$$

加上二阶导数的范数平方，再用 $\|D^2u\|_2^2=\|\Delta u\|_2^2$，便得到所给常数。由 $C_c^\infty(\Omega)$ 到 $H_0^2(\Omega)$ 的闭包，估计对整个夹持空间成立。

</div>

<div data-mb-solution="sol-biharmonic-01-weak-reciprocity" data-mb-for="biharmonic-01-weak-reciprocity">

**1.2** 在 $u_f$ 的弱式中取试验函数 $u_g$，再在 $u_g$ 的弱式中取试验函数 $u_f$。于是

$$
\int_\Omega f u_g
=\int_\Omega \Delta u_f\,\Delta u_g
=\int_\Omega g u_f .
$$

当 $f=g$，两解由唯一性相等，此量就是 $\|\Delta u_f\|_2^2\ge0$。

</div>

<div data-mb-solution="sol-biharmonic-01-uniform-load-states" data-mb-for="biharmonic-01-uniform-load-states">

**1.3** 从正文的多项式可得

$$
\begin{aligned}
u_{\mathrm C}'(r)&=(4r^3-4r)/64, &
u_{\mathrm N}'(r)&=(4r^3-8r)/64,\\
\Delta u_{\mathrm C}(r)&=(16r^2-8)/64, &
\Delta u_{\mathrm N}(r)&=(16r^2-16)/64.
\end{aligned}
$$

因此在 $r=1$，径向导数分别为 $0,-1/16$，Laplace 量分别为 $1/8,0$。两解都在边缘取得零位移，夹持解还取零法向斜率，Navier 解的第二组零数据是 Laplace 量。

</div>

<div data-mb-solution="sol-biharmonic-01-one-boundary-nonunique" data-mb-for="biharmonic-01-one-boundary-nonunique">

**1.4** 对 $u=c(1-r^2)$，$\Delta u=-4c$ 是常数，故 $\Delta^2 u=0$，且 $u(1)=0$。若另加夹持条件，则 $\partial_\nu u|_{r=1}=u'(1)=-2c=0$，迫使 $c=0$。若另加 Navier 条件，则 $\Delta u(1)=-4c=0$，也只保留 $c=0$。

</div>

<div data-mb-solution="sol-biharmonic-01-radial-forcing" data-mb-for="biharmonic-01-radial-forcing">

**1.5** 对 $u=Ar^6+Br^2+C$，

$$
\Delta u=36Ar^4+4B,\qquad \Delta^2u=576Ar^2 .
$$

所以 $A=1/576$，而 $u(1)=0$ 要求 $C=-A-B$。夹持条件给 $6A+2B=0$，故 $B=-3A$、$C=2A$。Navier 条件给 $36A+4B=0$，故 $B=-9A$、$C=8A$。两解分别为

$$
u_{\mathrm C}(r)=\frac{r^6-3r^2+2}{576},\qquad
u_{\mathrm N}(r)=\frac{r^6-9r^2+8}{576}.
$$

圆心值分别为 $1/288$ 与 $1/72$。

</div>

## 第二章　圆盘点源的显式 Green 核与正性

<div data-mb-solution="sol-biharmonic-02-centered-pole" data-mb-for="biharmonic-02-centered-pole">

**2.1** 当 $y=0$，$q=r^2$、$b=1-r^2$、$Q=1$，所以

$$
G(x,0)=\frac{1-r^2+r^2\log r^2}{16\pi},\qquad G(0,0)=\frac1{16\pi}.
$$

用 $\Delta r^2=4$ 和引理 2.1 的第一步计算，得

$$
\Delta_x G(x,0)=\frac{-4+8(\log r+1)}{16\pi}
=\frac{2\log r+1}{4\pi}\qquad(0<r<1).
$$

$\log r$ 在穿孔圆盘内调和，因此再做一次 Laplace 运算得到零。原点处的分布点源由引理 2.1 的第二步给出。

</div>

<div data-mb-solution="sol-biharmonic-02-harmonic-correction" data-mb-for="biharmonic-02-harmonic-correction">

**2.2** 反演点为 $y/|y|^2=(2,0)$，所以 $Q=|x-(2,0)|^2/4$。因此 $h=\log Q=2\log|x-(2,0)|-\log4$ 在不含 $(2,0)$ 的闭圆盘邻域光滑且调和。从 $\Delta h=0$ 算得

$$
\Delta(qh)=4h+4(x-y)\cdot\nabla h.
$$

右侧再作用 $\Delta$，第一项给零，第二项给 $4(2\Delta h+(x-y)\cdot\nabla\Delta h)=0$。于是 $\Delta_x^2(q\log Q)=0$。

</div>

<div data-mb-solution="sol-biharmonic-02-boundary-quadratic" data-mb-for="biharmonic-02-boundary-quadratic">

**2.3** 当 $x\to x_0$，$q\to|x_0-y|^2>0$ 且 $b\to0$。在 $s=b/q$ 处用 $\log(1+s)=s-s^2/2+O(s^3)$，得到

$$
G(x,y)=\frac1{16\pi}\left(\frac{b^2}{2q}
                         +O\left(\frac{b^3}{q^2}\right)\right).
$$

除以 $(1-|x|^2)^2$ 后，由 $b=(1-|x|^2)(1-|y|^2)$，首项成为 $(1-|y|^2)^2/(32\pi q)$，余项因 $q$ 远离零而趋于零。再取 $q$ 的极限，得到所求结果。

</div>

<div data-mb-solution="sol-biharmonic-02-center-load-integral" data-mb-for="biharmonic-02-center-load-integral">

**2.4** 对称性给出 $G(0,y)=G(y,0)$。按极坐标积分，

$$
\begin{aligned}
\int_DG(0,y)\,dy
&=\frac18\int_0^1 (1-r^2+r^2\log r^2)r\,dr\\
&=\frac18\left(\frac12-\frac14-\frac18\right)
=\frac1{64}.
\end{aligned}
$$

最后一积分 $\int_0^1r^3\log r^2\,dr=-1/8$ 可在 $s=r^2$ 换元后对 $\tfrac12\int_0^1s\log s\,ds$ 分部积分得到。结果与第一章的 $u_{\mathrm C}(0)$ 一致。

</div>

<div data-mb-solution="sol-biharmonic-02-radius-scaling" data-mb-for="biharmonic-02-radius-scaling">

**2.5** 对 $\phi\in C_c^\infty(D_R)$，令 $\phi_R(z)=\phi(Rz)$。换元 $x=Rz$ 时面积因子为 $R^2$，而 $\Delta^2\phi(Rz)=R^{-4}\Delta_z^2\phi_R(z)$。因此

$$
\int_{D_R}G_R(x,y)\Delta^2\phi(x)\,dx
=\int_D G(z,y/R)\Delta_z^2\phi_R(z)\,dz
=\phi_R(y/R)=\phi(y).
$$

故 $\Delta_x^2G_R=\delta_y$。在 $|x|=R$ 上，缩放前的核值为零，缩放后的法向导数是原核法向导数乘 $R$，也为零。点源与取值点都在原点时，$G_R(0,0)=R^2/(16\pi)$。

</div>
