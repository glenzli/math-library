# 第七章　微分方程能在哪些方向排除奇性

只知道 $Pu$ 光滑，能不能断定 $u$ 光滑？若 $P=\partial_y$，一个只依赖 $x$ 的跳跃函数就成为反例：方程看不到它。但若只问那些频率中 $y$ 分量不为零的方向，情形不同。对常系数算子，可以看符号在高频下是否允许除法；真正需要处理的是，选取小窗以后，原来的方程还会多出哪些项。

## 7.1 大频率时能除以什么

在开集 $\Omega\subset\mathbb R^n$ 上，设
$$
P=\sum_{|\alpha|\le m}a_\alpha\partial^\alpha,\qquad
p(\zeta)=\sum_{|\alpha|\le m}a_\alpha(i\zeta)^\alpha,\qquad
p_m(\zeta)=\sum_{|\alpha|=m}a_\alpha(i\zeta)^\alpha ,
$$
其中 $m\ge1$ 是算子的实际阶数，$a_\alpha$ 为常数。这里 $\alpha$ 是微分的多重指标，$\zeta$ 才是频率。取普通分布导数 $\partial$，所以符号中带 $i$。**定义 7.1（特征方向）。** 若 $\zeta\ne0$ 且 $p_m(\zeta)=0$，称 $\zeta$ 为特征方向；它们组成 $\operatorname{Char}(P)$。其余非零方向称为椭圆方向。

由于 $p_m$ 齐次，只需在方向球面上判断是否为零。若开锥 $\Gamma$ 的方向闭包全落在椭圆方向中，紧致性给出正数 $c$，使 $|p_m(\zeta)|\ge c|\zeta|^m$ 在 $\Gamma$ 内成立。低次项在 $|\zeta|\ge1$ 时至多为 $C|\zeta|^{m-1}$。因此取 $R\ge\max(1,2C/c)$ 便有
$$
|p(\zeta)|\ge\frac{c}{2}|\zeta|^m\qquad(\zeta\in\Gamma,\ |\zeta|\ge R).
\tag{7.1}
$$
这并不要求 $p$ 从不为零，只要求它在所选方向的一切充分大频率上不为零，并有合适的定量下界。

## 7.2 小窗会损失一阶，方程又赚回一阶

记 $\langle\zeta\rangle=1+|\zeta|$。先把第五章的卷积估计应用于固定幂次，而不要求快降。**引理 7.2（幂界在较小锥内仍成立）。** 若 $F$ 全局至多多项式增长、在 $\Gamma$ 中满足 $|F(\zeta)|\le C\langle\zeta\rangle^s$（$s\in\mathbb R$），而 $g$ 全局快降，那么 $g*F$ 在每个方向闭包留在 $\Gamma$ 内的开锥 $\Gamma'$ 仍有 $C'\langle\zeta\rangle^s$ 界。

**证明。** 同引理 5.1，对 $\zeta\in\Gamma'$ 分成 $|\sigma|\le\delta|\zeta|$ 和其补集，$\delta>0$ 由角度间隔选得足够小。在第一部分，$\zeta-\sigma$ 仍在 $\Gamma$，且 $\langle\zeta-\sigma\rangle$ 与 $\langle\zeta\rangle$ 的比在两个正的常数之间；无论 $s$ 正或负，积分都由 $C'\langle\zeta\rangle^s\|g\|_1$ 控制。对剩下的部分，只用 $F$ 的全局多项式界。按引理 5.1 的尾部估计，可利用 $g$ 的任意次快降使这里为 $O(\langle\zeta\rangle^{-N})$，取 $N\ge\max(0,-s)$ 即可。绝对收敛及有界频率上的界也由全局多项式增长和 $g$ 快降得出。

**定理 7.3（常系数算子的逐方向椭圆正则性）。** 对 $u\in\mathcal D'(\Omega)$，
$$
\operatorname{WF}(Pu)\subseteq\operatorname{WF}(u)
\subseteq\operatorname{WF}(Pu)\cup(\Omega\times\operatorname{Char}(P)).
\tag{7.2}
$$
特别地，在任何椭圆方向上，$u$ 和 $Pu$ 是否有奇性完全相同。在特征方向上，一般不能作这样的等同。

**证明。** 第一包含是第五章命题 5.5。设 $(x_0,\zeta_0)\notin\operatorname{WF}(Pu)$，并假设 $\zeta_0$ 是椭圆方向。令 $f=Pu$，取见证 $f$ 快降的窗，在它恒等于 $1$ 的开邻域 $V$ 内工作。取开锥 $\Gamma_0$ 围绕 $\zeta_0$，方向闭包同时留在见证锥和椭圆方向中。对每个支撑在 $V$ 内的截断 $\chi$，$\widehat{\chi f}$ 由推论 5.2 在 $\Gamma_0$ 快降。预先固定一个方向闭包留在 $\Gamma_0$ 中的目标锥 $\Gamma_*$，仍包含 $\zeta_0$；也固定两扇窗 $\chi_0,\chi_*$，令 $\chi_*=1$ 于 $x_0$ 附近，$\chi_0=1$ 于 $\operatorname{supp}\chi_*$ 附近，两扇窗的支撑均留在 $V$。

要得到多大的衰减阶，可自行选择一个正整数 $J$。在这两扇固定窗之间插入 $J-1$ 扇窗，使 $\chi_{j-1}=1$ 于 $\operatorname{supp}\chi_j$ 的邻域，而 $\chi_J=\chi_*$。在 $\Gamma_0,\Gamma_*$ 之间同样选 $J-1$ 个锥，使 $\Gamma_j$ 的方向闭包留在 $\Gamma_{j-1}$ 中，且 $\Gamma_J=\Gamma_*$。已知最外层 $\widehat{\chi_0u}$ 有一个全局多项式界 $C\langle\zeta\rangle^q$，这里 $q$ 在改变 $J$ 时保持固定。假设已知 $\widehat{\chi_{j-1}u}$ 在 $\Gamma_{j-1}$ 内为 $O(\langle\zeta\rangle^s)$，要求出下一层的幂次。

从 $P$ 的乘积公式，
$$
P(\chi_j u)=\chi_j f+[P,\chi_j](\chi_{j-1}u),\qquad
[P,\chi_j]v=P(\chi_jv)-\chi_j Pv .
\tag{7.3}
$$
等式内可以换成 $\chi_{j-1}u$，因为交换子系数支撑在 $\operatorname{supp}\chi_j$ 内，而上一扇窗在那里附近恒为 $1$。交换子的每一项至少有一次求导落在 $\chi_j$ 上，故只由有限个 $b_\beta\partial^\beta$ 构成，$b_\beta$ 光滑紧支撑、$|\beta|\le m-1$。对 $\partial^\beta(\chi_{j-1}u)$ 作 Fourier 变换，只会把幂次加上 $|\beta|$；再乘上 $b_\beta$，引理 7.2 与第四章推论 4.7 保证较小锥 $\Gamma_j$ 中仍有该幂界。故式（7.3）的变换在 $\Gamma_j$ 内整体是 $O(\langle\zeta\rangle^{s+m-1})$，其中 $\widehat{\chi_j f}$ 可以取任意衰减阶。左边是 $p(\zeta)\widehat{\chi_j u}(\zeta)$；在高频用式（7.1）相除，得到
$$
\widehat{\chi_j u}(\zeta)=O(\langle\zeta\rangle^{s-1})\qquad(\zeta\in\Gamma_j).
$$
有界频率上由紧支撑分布的变换连续性补足。于是从 $q$ 出发，做 $J$ 次便在**同一**目标窗 $\chi_*$ 与**同一**角锥 $\Gamma_*$ 上得到 $O(\langle\zeta\rangle^{q-J})$。对于每个需要的衰减阶选足够大的 $J$，就得快降，证明了第二包含。

这个证明每缩一次窗能够多得一阶：分母给了 $m$ 阶，而交换子最多带来 $m-1$ 阶。只用一扇窗直接除以 $p$，会漏掉交换子的贡献。更一般的光滑变系数算子与伪微分法有自己的证明，本章只处理常系数；可与 [Melrose 第九讲的局部逆构造](https://math.mit.edu/~rbm/18-155-F15/L9.pdf) 比较。

## 7.3 两种具体后果

**例题 7.4（泊松方程）。** $\Delta$ 的最高次符号为 $-|\zeta|^2$，没有非零特征方向。因此 $\Delta u=f$ 时两者的波前集相同。若 $f$ 在一个开集内光滑，利用定理 5.4，$u$ 在同一开集也由光滑函数表示。这个结论不依赖于边界值，但只保证开集内部，不能外推到它的边界。

**例题 7.5（匀速移动的断面）。** 在坐标 $(t,x)$ 中，取常速 $c$ 和 $u(t,x)=\mathbf 1_{\{x>ct\}}$。由第六章，波前都指向 $(-c,1)$ 的非零倍数。直接求分布导数，$\partial_t u=-c\,\delta(x-ct)$、$\partial_x u=\delta(x-ct)$：第一式也可把测试函数写到变换 $x=s+ct$ 下并分部积分得到。因此 $(\partial_t+c\partial_x)u=0$。这个算子的符号为 $i(\tau+c\xi)$，恰好在该断面的余法向上为零。方程容许这些方向有奇性，不是所有方向都有奇性，也不等于给出了沿特征集传播的一般定理。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1**　在二维令 $P=1+\partial_x^2+2\partial_y^2$。指出完整符号的零点，证明其最高次符号仍没有非零特征方向，并求出一个在 $|(\xi,\tau)|\ge 2$ 时的二次下界。若 $Pu$ 光滑，$u$ 是否也光滑？

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2**　求 $\partial_y T_{a,\varphi}$ 的波前集，只使用第四至第七章的结论。解释为什么换成对平面密度 $T_{1,0}$ 做一个切向坐标导数，结论可能完全不同。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3**　令 $\langle w,f\rangle=\int_0^\infty f(t,ct)\,dt$。证明 $(\partial_t+c\partial_x)w=\delta_{(0,0)}$，求 $t<0$、$t>0$ 和原点处的波前方向；说明原点为何比沿半直线的内部多出方向。

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4**　取 $c>0$，令 $u(t,x)=\mathbf 1_{\{x>ct\}}+\mathbf 1_{\{x>-ct\}}$。证明 $(\partial_t^2-c^2\partial_x^2)u=0$。在两直线交点处，求全部波前方向，证明没有既不是第一条边也不是第二条边的余法向。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5**　在二维对 $P=\partial_x$，比较 $u_1=\delta(y)$ 与 $u_2=x\delta(y)$ 的波前集以及作用后各自的波前集。两者的奇性是否都在特征方向上？在特征方向上，奇性是否必然消失？

</div>
