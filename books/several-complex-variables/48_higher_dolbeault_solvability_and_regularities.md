# 第四十八章　高一次的形式也能解，解的光滑性从哪里来

对于 $\bar\partial u=f$，当未知量 $u$ 是函数时，两个解相减得到一个弱全纯函数，可以用全纯函数的局部估计直接恢复光滑性。当未知量已经是一形式时，相减只得到一个弱闭形式，系数未必全纯。为取得光滑解，要从众多弱解中特意选一个，并把它满足的第二条方程和原方程合成一个具有 Laplace 主部的系统。

## 48.1　加权存在定理的高次数版本

设 $D\subset\mathbb C^n$ 为拟凸域。用 $A^{p,q}(D)$ 表示 $D$ 上光滑的 $(p,q)$ 形式，其中 $0\le p,q\le n$，次数超出范围时取零空间。先对 $p=0$ 采用 $\bar\partial=\sum_j\mathrm d\bar z_j\wedge\partial_{\bar z_j}$，取递增指标的楔基正交；$\bar\partial^2=0$ 由反对称楔积与导数交换得到。对一般 $p$，以 $\mathrm dz_I$ 先于 $\mathrm d\bar z_J$ 的顺序书写，因而 $\bar\partial(\mathrm dz_I\wedge a)=(-1)^p\mathrm dz_I\wedge\bar\partial a$。

**外部输入定理（Hörmander 高次数带权估计）。** 若 $\phi\in C^2(D,\mathbb R)$ 且 $\mathcal L_\phi(z;\xi)\ge c\|\xi\|_2^2$，其中 $c>0$ 为常数，给定 $1\le q\le n$、$0\le p\le n$ 及一个 $L^2_\phi$ 的弱 $\bar\partial$ 闭 $(p,q)$ 形式 $f$，则有一个 $L^2_\phi$ 的 $(p,q-1)$ 形式 $u$ 满足弱方程 $\bar\partial u=f$，且
$$
          q c\int_D |u|^2e^{-\phi}\,\mathrm dV
                  \le\int_D |f|^2e^{-\phi}\,\mathrm dV .
\tag{48.1}
$$
这是 [Hörmander，Acta Mathematica 113 (1965)，Theorem 2.2.1′，第 105 页，式 (2.2.2)](https://doi.org/10.1007/BF02391775) 中曲率下界取常数 $e^\kappa=c$ 的版本。该定理的拟凸假设由连续 psh 穷竭满足；这里使用弱存在估计，不把第四十三章的 $(0,1)$ 证明直接当成任意次数的证明。

对任意光滑闭 $f$，可按[第四十六章](46_global_additive_cousin_on_pseudoconvex_domains.md)选择权重：先取光滑严格 psh 穷竭 $\psi\ge0$，令 $m_j=\int_{\{j\le\psi<j+1\}}|f|^2\,\mathrm dV$，再选光滑凸不减的 $\lambda$ 使 $\lambda(t)\ge j+1+\log(1+m_j)$ 于 $t\ge j$。这只用到每个壳层相对紧，不依赖形式次数。则 $\phi=\lambda(\psi)+\|z\|_2^2$ 给出 $c=1$，且 $\int_D |f|^2e^{-\phi}\,\mathrm dV\le\sum_j e^{-j-1}$，所以 (48.1) 提供一个弱解。

## 48.2　最小范数解多满足一条方程

令 $T$ 是从 $(p,q-1)$ 到 $(p,q)$ 的最大弱 $\bar\partial$ 算子。其核在 $L^2_\phi$ 中闭，由分布等式在局部 $L^2$ 极限下保留可见。从任意解中减去它在 $\ker T$ 上的正交投影，得最小范数解 $u$；范数不会增加。若 $q\ge2$，每个紧支撑光滑 $(p,q-2)$ 形式 $v$ 满足 $\bar\partial v\in\ker T$，故
$$
 \langle u,\bar\partial v\rangle_\phi=0.
$$
这正是形式伴随的分布方程 $\bar\partial_\phi^\sharp u=0$。$q=1$ 时向下的形式空间为零，此式自动成立。于是选出的解满足
$$
 \bigl(\bar\partial_\phi^\sharp\bar\partial+
              \bar\partial\bar\partial_\phi^\sharp\bigr)u
              =\bar\partial_\phi^\sharp f .
\tag{48.2}
$$

令 $E_j$ 为左楔乘 $\mathrm d\bar z_j$ 的算子，$I_j$ 为它对系数标准内积的伴随（从楔积基上把对应因子缩去，带原来的排列符号）。在楔积基上检查插入与删除，给
$$
 I_jE_k+E_kI_j=\delta_{jk}\,\mathrm{Id}.
$$
同第二十四章的内部形式伴随公式，$\bar\partial_\phi^\sharp=\sum_jI_j(-\partial_{z_j}+\phi_{z_j})$。在 (48.2) 中，二阶混合项借上述反交换关系变成 $-\sum_j\partial_{z_j}\partial_{\bar z_j}$，即对每个系数的 $-\Delta/4$；剩下是系数光滑的一阶或零阶项。这里使用刚才选出的光滑权，不从弱解推断任意粗糙权下的正则性。

## 48.3　一次局部 Fourier 估计提高一阶

设 $u$ 的系数在局部 Sobolev 空间 $H^s_{\mathrm{loc}}$，其中 $s\ge0$ 为整数；初始 $s=0$ 来自局部平方可积。取紧支撑光滑截断 $\theta$ 于 $D$。由 (48.2) 及对 $\Delta$ 使用乘积法则，
$$
        (1-\Delta)(\theta u)\in H^{s-1}(\mathbb R^{2n}),
\tag{48.3}
$$
其中乘积都延为零到全空间。原因是方程右边光滑，所有剩下的项只含 $u$ 或它的一阶导数乘光滑紧支撑系数；在支撑的稍大邻域先取一份截断，就可以按 Leibniz 法则检查。$s=0$ 时一阶项可写成一个 $L^2$ 函数的弱导数加 $L^2$ 项，因此属于 $H^{-1}$。

用全空间的 Fourier 定义：$w\in H^t$ 意味着 $(1+|\xi|^2)^{t/2}\widehat w(\xi)$ 平方可积（选取使 $\Delta$ 的符号为 $-|\xi|^2$ 的变换约定）。$1-\Delta$ 的符号是 $1+|\xi|^2$，所以 (48.3) 直接给 $\theta u\in H^{s+1}$。让 $\theta$ 在任意指定紧集附近等于一，递推知 $u$ 局部属于所有整数阶的 Sobolev 空间。若 $s>k+n$，用 Cauchy–Schwarz 对 Fourier 变换积分可得 $|\xi|^k\widehat{\theta u}(\xi)$ 可积，因为 $\int(1+|\xi|^2)^{k-s}\,\mathrm d\xi<\infty$ 于实维数 $2n$。Fourier 反演于是给 $C^k$ 代表；$k$ 任意，$u$ 有光滑代表。

这就证明，在拟凸域中每个光滑闭 $(p,q)$ 形式（$q\ge1$）都有光滑 $(p,q-1)$ 的原形式。若把某个光滑 $(p,q)$ 形式视为闭形式模掉所有 $\bar\partial$ 像所得到的类，这称为 **Dolbeault 上同调**；上面的结论即 $H^{p,q}_{\bar\partial}(D)=0$ 对 $q>0$。$q=0$ 则是全纯 $p$ 形式，而不是同样的消失结论。

## 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 在 $\mathbb C^2$ 取 $f=z_2^b\bar z_1^{\,a}\,\mathrm d\bar z_1\wedge\mathrm d\bar z_2$，其中 $a,b\ge0$ 为整数。核对闭性并给出一个显式的 $(0,1)$ 形式 $u$ 使 $\bar\partial u=f$。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 在 $\mathbb C^2$ 取 $\phi=\lambda\|z\|_2^2$，$\lambda>0$，$f=\mathrm d\bar z_1\wedge\mathrm d\bar z_2$。验证 $u=(\bar z_1\,\mathrm d\bar z_2-\bar z_2\,\mathrm d\bar z_1)/2$ 是解，计算其平方范数，并比较 (48.1) 的上界。

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 对任意递增楔积基向量，验证 $I_jE_k+E_kI_j=\delta_{jk}\mathrm{Id}$。据此算出 $\phi=0$ 时 (48.2) 中二阶算子的完整表达式。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 若 $q\ge2$，两个光滑解 $u,u'$ 的差为何总能写为 $\bar\partial w$？对 $q=1$，差的正确描述是什么？给一个 $q=2$ 的例子说明差的系数不必全纯。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 在 $\mathbb C^2$ 中取 $f=\bar z_1\,\mathrm dz_1\wedge\mathrm d\bar z_1$，找一个 $(1,0)$ 形式 $u$ 使 $\bar\partial u=f$。说明为什么将一元 $(0,1)$ 解直接乘在 $\mathrm dz_1$ 的右侧时需核对负号。

</div>

[本章习题解答](SOLUTIONS.md#第四十八章)
