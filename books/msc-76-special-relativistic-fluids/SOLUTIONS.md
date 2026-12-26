# 习题解答

下面按正文顺序给出计算。除非题目另有说明，度量取 $(-+++)$，时间和空间单位满足 $c=1$。

## 第一章

<div data-mb-solution="projection-matrix-for-fixed-speed-answer" data-mb-for="projection-matrix-for-fixed-speed">

**1.1** 此时 $\gamma=5/4$，$u^\mu=(5/4,3/4,0,0)$，而 $u_\nu=(-5/4,3/4,0,0)$。因此 $P=I+u\otimes u_\flat$ 在 $t$、$x$ 坐标上的块是

$$
\frac1{16}\begin{pmatrix}-9&15\\-15&25\end{pmatrix}.
$$

第一行作用在 $(5/4,3/4)$ 上得到 $(-45+45)/64=0$，第二行得到 $(-75+75)/64=0$。对于 $(3/4,5/4)$，两行依次给出 $(-27+75)/64=3/4$ 和 $(-45+125)/64=5/4$。其余两个坐标的投影为恒等。

</div>

<div data-mb-solution="independent-number-conservation-answer" data-mb-for="independent-number-conservation">

**1.2** 静止流体的张量为常量矩阵 $\operatorname{diag}(e_0,p_0,p_0,p_0)$，故各个 $\partial_\mu T^{\mu\nu}$ 都为零。粒子流为 $(n_0e^t,0,0,0)$，有 $\partial_\mu N^\mu=n_0e^t>0$。选择常量 $e$ 时，题设允许 $n$ 独立变化；若另要求 $e=\mathscr E(n)$ 且 $\mathscr E'>0$，这一构造便不再满足状态关系。

</div>

<div data-mb-solution="isentropic-power-density-law-answer" data-mb-for="isentropic-power-density-law">

**1.3** $\mathscr E'(n)=C\Gamma n^{\Gamma-1}$，所以 $p=(\Gamma-1)e$，$w=\Gamma e=C\Gamma n^\Gamma$。链式法则给出

$$
De+w\theta=C\Gamma n^{\Gamma-1}Dn+C\Gamma n^\Gamma\theta
=C\Gamma n^{\Gamma-1}(Dn+n\theta).
$$

对于 $n>0$，前面的系数严格为正；能量式等价于粒子数式。本题若取 $\Gamma<1$，允许 $p<0$，所需的 $w>0$ 仍然成立。

</div>

<div data-mb-solution="coordinate-and-proper-acceleration-answer" data-mb-for="coordinate-and-proper-acceleration">

**1.4** 对只依赖 $t$ 的量，$D=\gamma\partial_t$。由 $\gamma'=\gamma^3vv'$ 以及

$$
(\gamma v)'=\gamma v'+\gamma^3v^2v'
=\gamma^3v'
$$

得到 $a^0=\gamma^4vv'$、$a^1=\gamma^4v'$。因此

$$
(a^1)^2-(a^0)^2=\gamma^8(1-v^2)(v')^2=\gamma^6(v')^2,
$$

即固有加速度的大小为 $\gamma^3|v'|$。若 $p$ 是常数，动量式成为 $w a^\alpha=0$；由 $w>0$ 及 $\gamma>0$ 得 $v'=0$。

</div>

<div data-mb-solution="steady-shear-perfect-fluid-solution-answer" data-mb-for="steady-shear-perfect-fluid-solution">

**1.5** 沿每条流线的导数为 $D=\gamma(y)(\partial_t+v(y)\partial_x)$。它作用在只依赖 $y$ 的 $e,n,u^\mu$ 上都为零，所以 $De=Dn=0$，$a^\mu=0$。此外 $\theta=\partial_t\gamma(y)+\partial_x(\gamma(y)v(y))=0$，因为 $u^2=u^3=0$。压强常量给出 $P^{\alpha\nu}\partial_\nu p=0$，故两条投影式和粒子数式全都成立。

</div>

## 第二章

<div data-mb-solution="linear-wave-equation-in-rest-frame-answer" data-mb-for="linear-wave-equation-in-rest-frame">

**2.1** 对 $q_t+w_0b_x=0$ 取时间导数，得 $q_{tt}=-w_0 b_{xt}$。对 $w_0b_t+\chi q_x=0$ 取空间导数，得 $w_0b_{tx}=-\chi q_{xx}$。光滑性使混合导数相等，故 $q_{tt}-\chi q_{xx}=0$。在 $t=0$ 直接用第一式得到 $q_t(0,x)=-w_0 b'_0(x)$；$q(0,x)=q_0(x)$。

</div>

<div data-mb-solution="direction-of-left-acoustic-characteristic-answer" data-mb-for="direction-of-left-acoustic-characteristic">

**2.2** 代入 (2.3)，

$$
\lambda_+=\frac{5/6}{7/6}=\frac57,\qquad
\lambda_-=\frac{1/6}{5/6}=\frac15.
$$

一般地，$|v_\ast|<1$ 与 $0<c_s\le1$ 保证 $1-v_\ast c_s>0$，所以 $\lambda_-$ 的符号由 $v_\ast-c_s$ 决定。当 $v_\ast>c_s$ 时它为正，当 $v_\ast=c_s$ 时为零，其余允许的 $v_\ast<c_s$ 时为负。若 $c_s=1$，只有第三种情况可能发生。

</div>

<div data-mb-solution="zero-sound-speed-jordan-mode-answer" data-mb-for="zero-sound-speed-jordan-mode">

**2.3** $\chi=0$ 使第二式成为 $b_t=0$，故 $b=A\sin(kx)$。第一式给 $q_t=-w_0 A k\cos(kx)$；用 $q_0=0$ 积分即

$$
q=-w_0 A k t\cos(kx).
$$

若把两个初值分别当作两个互不耦合的静止波，初为零的 $q$ 会一直为零。实际方程仍含 $b_x$；重根的系数矩阵只有一个独立特征向量。

</div>

<div data-mb-solution="negative-pressure-derivative-growing-mode-answer" data-mb-for="negative-pressure-derivative-growing-mode">

**2.4** $q_{tt}=\omega^2q$，$q_{xx}=-k^2q$，所以波动式要求 $\omega^2=-\chi k^2=k^2/2$。取 $\omega=k/\sqrt2$ 与

$$
b(t,x)=-\frac{\omega}{w_0 k}e^{\omega t}\sin(kx).
$$

于是 $w_0b_x=-\omega q=-q_t$，而

$$
w_0 b_t+\chi q_x
=(-\omega^2/k-\chi k)e^{\omega t}\sin(kx)=0,
$$

两条一阶式都成立。

</div>

<div data-mb-solution="lightlike-and-spacelike-sound-directions-answer" data-mb-for="lightlike-and-spacelike-sound-directions">

**2.5** $c_s=1$ 时，$\lambda_+=(v_\ast+1)/(1+v_\ast)=1$，$\lambda_-=(v_\ast-1)/(1-v_\ast)=-1$。对于 $s=\sqrt2$ 的右行方向，取 $v_\ast=-1/\sqrt2$。沿共动方向有 $dx'/dt'=\sqrt2$，因此

$$
\frac{dt}{dt'}=\gamma_\ast(1+v_\ast\sqrt2)=0,\qquad
\frac{dx}{dt'}=\gamma_\ast(\sqrt2+v_\ast)=\frac{\gamma_\ast}{\sqrt2}\ne0.
$$

所以实验室坐标里这条方向没有有限的 $dx/dt$。

</div>

## 第三章

<div data-mb-solution="dust-primitive-recovery-answer" data-mb-for="dust-primitive-recovery">

**3.1** $p=0$ 时 $S/E=v$，所以 $v=3/5$、$\gamma=5/4$。由 (3.2) 得 $e=5-9/5=16/5$；由 $\mathcal N=n\gamma$ 得 $n=8$。动量通量为 $Sv=9/5$。

</div>

<div data-mb-solution="stiff-fluid-exact-recovery-answer" data-mb-for="stiff-fluid-exact-recovery">

**3.2** 当 $\kappa=1$ 时，

$$
E^2-S^2=e^2\frac{(1+v^2)^2-4v^2}{(1-v^2)^2}=e^2,\qquad
E+e=\frac{2e}{1-v^2}.
$$

于是取正根 $e=\sqrt{E^2-S^2}$，以 $S=2ev/(1-v^2)$ 除以 $E+e$ 即得 $v=S/(E+e)$。这里 $p'(e)=1$，静止背景的声速为 $1$。

</div>

<div data-mb-solution="dominant-energy-failure-near-null-observer-answer" data-mb-for="dominant-energy-failure-near-null-observer">

**3.3** 取 $X=(1,4/5,0,0)$，其时间分量为正，Lorentz 平方为 $-1+16/25=-9/25<0$。共动系中的能流为 $J(X)=(1,-6/5,0,0)$，Lorentz 平方为 $-1+36/25=11/25>0$，故它类空间。若要把 $X$ 归一为观测者四速度，可乘 $5/3$；同样的正倍数作用在 $J(X)$ 上，不改变其因果类型。

</div>

<div data-mb-solution="primitive-inverse-near-energy-boundary-answer" data-mb-for="primitive-inverse-near-energy-boundary">

**3.4** $y(v)$ 单调且右端点极限为 $1$，所以 $y\to1^-$ 时 $v\to1^-$。逆函数求导得

$$
\frac{dv}{dy}
=\frac{(1+\kappa v^2)^2}{(1+\kappa)(1-\kappa v^2)}.
$$

若 $0\le\kappa<1$，令 $v\to1^-$ 后得到有限值 $(1+\kappa)/(1-\kappa)$。若 $\kappa=1$，分子趋于 $4$，分母趋于 $0$ 且在内部一直为正，故导数趋于 $+\infty$。

</div>

<div data-mb-solution="superluminal-equation-nonunique-recovery-answer" data-mb-for="superluminal-equation-nonunique-recovery">

**3.5** 比值式是 $6/5=5v/(1+4v^2)$，整理得 $24v^2-25v+6=(8v-3)(3v-2)=0$，故 $v=3/8$ 或 $2/3$。由 (3.2) 依次得到 $e=11/20$ 与 $1/5$。对 $v=3/8$，

$$
E=\frac{11}{20}\frac{100/64}{55/64}=1,\qquad
S=\frac{11}{20}\frac{15/8}{55/64}=\frac65.
$$

对 $v=2/3$，

$$
E=\frac15\frac{25/9}{5/9}=1,\qquad
S=\frac15\frac{10/3}{5/9}=\frac65.
$$

因此两个原始状态确实给出同一守恒数据。各自的动量通量 $Sv+4e$ 分别为 $53/20$ 和 $8/5$；若不知道应选哪个分支，单从给定的 $E,S$ 也不能确定它。

</div>
