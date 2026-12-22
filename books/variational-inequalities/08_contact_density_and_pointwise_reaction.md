# 第八章　接触区的反力可以逐点算出来

当一张膜贴在障碍上时，障碍所给的反力恰好填补了膜的弯曲和外载之间的差。第七章给出的是这个反力的统一常数界，却没有说明在一块形状不规则的接触区里，能否把膜的二阶导数换成障碍的二阶导数。若接触区不是开集，不能直接对等式 $u=\psi$ 连续求两次导。本章从弱导数出发，证明差值的二阶导数在接触集上几乎处处为零，从而给出反力密度的精确公式。

## 8.1 在零集上，弱导数何时为零

沿用第六、七章的模型。区域 $\Omega\subset\mathbb R^d$ 有界，障碍 $\psi\in H_0^1(\Omega)$，外载 $f\in L^\infty(\Omega)$。令 $g=-\Delta\psi\in L^\infty(\Omega)$，等号在分布意义成立；$u\in H_0^1(\Omega)$ 是约束 $u\ge\psi$ 的唯一弱障碍解，$\lambda=-\Delta u-f$ 是它的反力。第七章已给出 $0\le\lambda\in L^\infty(\Omega)$，第六章的互补条件于是读成 $\int_\Omega \lambda(u-\psi)=0$。以 $w=u-\psi$ 表示膜与障碍间的间隙。还未选连续代表元，本章的集合和逐点公式均按几乎处处理解。

**引理 8.1（零集上的弱导数）。** 若 $v\in H^1_{\rm loc}(\Omega)$，则 $\nabla v=0$ 几乎处处于 $\{v=0\}$。若还知道 $v\in H^2_{\rm loc}(\Omega)$，则在同一零集上 $D^2v=0$ 几乎处处成立。

**证明。** 选一个光滑有界的实函数 $\theta$，使得 $\theta(s)=s$ 对 $|s|<1$ 成立、$\theta$ 在 $|s|>2$ 时为零，故 $\theta'$ 有界。对 $\delta>0$ 令 $v_\delta=\delta\theta(v/\delta)$。在任意有界的内部子域上，$|v_\delta|\le\delta\|\theta\|_\infty$ 给 $v_\delta\to0$ 于 $L^2$。Sobolev 链式法则给 $\nabla v_\delta=\theta'(v/\delta)\nabla v$。对 $v=0$ 的点该因子为一；对 $v\ne0$ 的点它最终为零，且统一有界。由支配收敛，梯度在局部 $L^2$ 收敛到 $\mathbf1_{\{v=0\}}\nabla v$。而函数本身趋零，所以该梯度极限作为分布也是零。若 $v$ 有二阶弱导数，则把同一个论证用到 $\partial_j v$；原先的零集除掉零测集后包含在 $\{\partial_j v=0\}$，所以 $\partial_i\partial_jv=0$ 在原先的零集上几乎处处成立。

**引理 8.2（只需要局部的二阶平方可积）。** 若 $v\in H^1_{\rm loc}(\Omega)$ 且分布 $\Delta v$ 由 $L^2_{\rm loc}(\Omega)$ 函数表示，则 $v\in H^2_{\rm loc}(\Omega)$。

**证明。** 取 $\eta\in C_c^\infty(\Omega)$，令 $V=\eta v$，零延拓到 $\mathbb R^d$。乘积法则给
$$
\Delta V=\eta\,\Delta v+2\nabla\eta\cdot\nabla v+v\,\Delta\eta\in L^2(\mathbb R^d).
$$
在 Fourier 变换的约定 $e^{-ix\cdot\xi}$ 下，$-|\xi|^2\widehat V=\widehat{\Delta V}$，而 $|\xi_i\xi_j|\le|\xi|^2$。由 Plancherel 定理，$-\xi_i\xi_j\widehat V$ 都是平方可积函数的 Fourier 变换，对应的分布正是 $\partial_{ij}V$；因此全部二阶弱导在 $L^2$。对每个紧子域可选 $\eta=1$ 于其邻域，便得到局部结论，不使用原区域的边界正则性。

## 8.2 把互补条件改写为密度恒等式

**定理 8.3（逐点反力界与间隙方程）。** 在本章的条件下，令 $C=\{w=0\}$、$D=\{w>0\}$，则
$$
\lambda=(g-f)\mathbf1_C,\qquad
0\le\lambda\le(g-f)_+,\qquad
\Delta w=(g-f)\mathbf1_D
\tag{8.1}
$$
几乎处处成立。等价地，$f\le-\Delta u\le\max(f,g)$。第二条是这个 Laplace 障碍问题的 Lewy–Stampacchia 界。

**证明。** $w\ge0,\lambda\ge0$ 且乘积积分为零，所以 $\lambda w=0$ 几乎处处，尤其在 $D$ 上 $\lambda=0$。由分布方程，$\Delta w=g-f-\lambda\in L^\infty(\Omega)$。应用引理 8.2 得到局部二阶弱导，再由引理 8.1 知 $\Delta w=0$ 几乎处处于 $C$。因此在 $C$ 上 $\lambda=g-f$；结合两区即得第一式，其中 $\lambda\ge0$ 强迫 $g-f\ge0$ 几乎处处于 $C$。这给第二式，再代回 $\Delta w=g-f-\lambda$ 得第三式。最后把 $-\Delta u=f+\lambda$ 代入即得写作上下界的版本。

注意 $g-f>0$ 并不是接触的充分条件。左端决定了接触区内的反力强度；膜是否实际贴在障碍上，还须看整体的解。也不应把 $\lambda$ 当成关于 $x$ 的连续函数，以下例子就有跳跃。关于接触集与椭圆变分不等式的经典背景，见 [Kinderlehrer 与 Stampacchia 的教材，第五章](https://epubs.siam.org/doi/10.1137/1.9780898719451.ch5)。

**例 8.4（同为向下的载荷，一段贴住而另一段悬空）。** 在 $(0,1)$ 上取 $\psi=0$、$f(x)=6x-4$，令
$$
u(x)=
\begin{cases}
0,&0<x\le 1/2,\\
(x-1/2)^2(1-x),&1/2<x<1.
\end{cases}
$$
这是非负的零边界函数。在 $x>1/2$，写 $s=x-1/2$，则 $u=\tfrac12s^2-s^3$，所以 $-u''=6s-1=6x-4=f$。在左段 $-u''=0$；两段的一阶导数在接点都为零，故分部积分没有单点反力。取 $\lambda=(4-6x)\mathbf1_{(0,1/2]}$，它非负、在 $u>0$ 的地方为零，且 $-u''=f+\lambda$，故由弱互补条件，这正是唯一的障碍解。在 $1/2<x<2/3$，$f$ 仍向下，但 $u$ 严格为正、反力为零。$f$ 甚至光滑，也没有避免反力在 $x=1/2$ 的跳跃。

## 习题

[查看本章题解](SOLUTIONS.md#第八章)

<div data-mb-exercise="ch08-ex01">

**练习 8.1。** 在 $(-1,1)$ 取 $\psi=1-x^2$、$f=2+x$。尝试将接触区写成 $(-1,a]$，由间隙连接条件 $w(a)=w'(a)=0$ 及 $w(1)=0$ 求一个 $a\in(-1,1)$，并验证得到的函数和反力确实是障碍问题的解。

</div>

<div data-mb-exercise="ch08-ex02">

**练习 8.2。** 在 $(-1,1)$ 中取 $v(x)=x_+$。验证第一弱导数属于 $L^2$，并直接用光滑测试计算第二导数。为什么仅凭 $v=0$ 于左半区，不能把一个可能的接触边界反力断言为有界密度？

</div>

<div data-mb-exercise="ch08-ex03">

**练习 8.3。** 给定任意紧集 $K\subset(0,1)$，构造某个光滑外载 $f$，使零障碍问题的接触集恰是 $K$（只看开区间内），而反力恒为零。提示：在 $(0,1)\setminus K$ 的每个连通间隔上取一枚正的光滑鼓包，使其端点处各阶导数都为零。

</div>

<div data-mb-exercise="ch08-ex04">

**练习 8.4。** 若只知道 $f,g\in L^2(\Omega)$、$\lambda\in L^2(\Omega)$，且弱方程和互补条件仍成立，证明 (8.1) 仍正确。指出这并未证明仅由 $f,g\in L^2$ 就能保证 $\lambda\in L^2$，也未推出 $\lambda\in L^\infty$。

</div>

<div data-mb-exercise="ch08-ex05">

**练习 8.5。** 若闭球 $\overline{B_r(x_0)}$ 在 $\Omega$ 内，并且 $f-g\ge c>0$ 几乎处处于该球内，利用一个显式的零边界抛物形函数，证明
$$
w(x)\ge \frac{c}{2d}(r^2-|x-x_0|^2)
\quad\text{几乎处处于 }B_r(x_0).
$$
这与接触区上的反力公式怎样相容？

</div>
