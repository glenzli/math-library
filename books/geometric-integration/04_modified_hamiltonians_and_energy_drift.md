# 第四章　有限阶修正 Hamilton 量与长时能量误差

同一只无摩擦摆用速度 Verlet 算很久，能量往往在最初的数值附近来回波动，而没有像前向 Euler 那样一路涨上去。说「因为它是辛的」还少了一步：辛性说的是相邻轨道之间的几何关系，能量却是单条轨道上的一个数。可以反过来问，能否稍微改动原来的运动方程，让这个数值步看起来是改后方程走出的精确一步？若能做到，即使只匹配到有限阶，改后方程的守恒量也能帮助估计真能量漂移。需要分清的是：近似守恒可以持续很久，数值点却未必还跟得上原轨道的相位。

## 4.1 不改步骤，改它所近似的系统

沿用第 3.4 节的正则坐标 $(q,p)$ 和矩阵 $J$，在相空间 $\mathbb R^{2m}$ 上取
$$
H(q,p)=T(p)+V(q),\qquad
T(p)=\frac12 p^{\mathsf T}M^{-1}p,
\tag{4.1}
$$
其中 $M$ 是实对称正定矩阵，$V$ 光滑，记 $v=M^{-1}p$、$g(q)=\nabla V(q)$。保持步长 $h$ 固定，数值更新 $S_h$ 是式（3.4）的速度 Verlet。下面的余项均在事先给定的状态紧集上一致；只在相关流存在的时间内使用它们。

**定义 4.1（有限阶修正 Hamilton 量）。** 给定一步法 $\Psi_h$ 及整数 $r\ge1$，若一族光滑函数 $K_h$ 满足：对每个紧集和充分小的 $|h|$，其 Hamilton 向量场 $X_{K_h}$ 的时间 $h$ 流与 $\Psi_h$ 的差为 $O(|h|^{r+1})$，就称 $K_h$ 在此意义下匹配数值步到 $r$ 阶。取时间 $h$ 流时，参数 $h$ 在函数 $K_h$ 中已经固定，并不随着流的时间参数变化。

这里追求的是有限个泰勒系数吻合。不预设能把无限多个修正项加成一个收敛函数，更不预设该流恰好等于原数值步。对一般 $V$，先求到第一个非零修正项，就能回答比固定时间收敛更长的问题。

## 4.2 交换子怎样变成能量项

仍记 $\mathcal D_{X_H}f=Df\,X_H$。对光滑函数 $F,G$，规定 Poisson 括号的顺序为
$$
\{F,G\}=(\nabla F)^{\mathsf T}J\nabla G,\qquad
\mathcal D_{X_H}f=\{f,H\}.
$$
记 $[P,Q]=PQ-QP$ 为算子交换子。按定义 3.3 的向量场 Lie 括号，
$$
[X_F,X_G]
=J D^2G\,J\nabla F-J D^2F\,J\nabla G
=X_{\{G,F\}},
\tag{4.2}
$$
因为对 $\nabla G^{\mathsf T}J\nabla F$ 求梯度，会得到 $D^2G J\nabla F-D^2F J\nabla G$。于是
$[\mathcal D_{X_F},\mathcal D_{X_G}]=\mathcal D_{X_{\{G,F\}}}$。
注意式（4.2）右边的括号顺序与左边相反，这是沿用第 3 章约定并将 Hamilton 函数放在 $\{f,H\}$ 的第二项造成的。

**定理 4.2（速度 Verlet 的四阶流匹配）。** 假定（4.1），令
$$
H_2(q,p)=
\frac1{12}v^{\mathsf T}D^2V(q)v
-\frac1{24}g(q)^{\mathsf T}M^{-1}g(q),
\qquad
\widetilde H_h=H+h^2H_2.
\tag{4.3}
$$
则 $\widetilde H_h$ 在定义 4.1 的意义下匹配 $S_h$ 到四阶；即在每个固定紧集上，
$$
S_h(z)-\phi_{X_{\widetilde H_h}}^h(z)=O(|h|^5).
\tag{4.4}
$$

**证明。** 写 $\mathsf a=\mathcal D_{X_V}$、$\mathsf b=\mathcal D_{X_T}$、$\mathsf c=\mathsf a+\mathsf b$。用第 3.2 节的拉回泰勒规则计算 $P_h f=f\circ S_h$。形式上把它记成
$$
P_h=I+h\mathsf c+\tfrac12 h^2\mathsf c^2+h^3P_3+h^4P_4+O(|h|^5).
$$
这里及以下的算子等式只比较有限个泰勒系数：先在任意光滑测试函数上应用时间导数，再对坐标函数取紧集上一致的泰勒余项。三阶系数的纯项 $\mathsf a^3,\mathsf b^3$ 与 $\mathsf c^3/6$ 一样；其他非交换单词的系数如下：
$$
\begin{array}{c|rrrrrr}
\text{单词}&\mathsf a^2\mathsf b&\mathsf a\mathsf b\mathsf a&\mathsf b\mathsf a^2&
\mathsf a\mathsf b^2&\mathsf b\mathsf a\mathsf b&\mathsf b^2\mathsf a\\ \hline
P_3&1/8&1/4&1/8&1/4&0&1/4\\
\mathsf c^3/6&1/6&1/6&1/6&1/6&1/6&1/6
\end{array}
$$
例如 $\mathsf a^2\mathsf b$ 只能来自第一个半步的二次项与中段的一次项，因而系数为 $1/8$；$\mathsf b\mathsf a\mathsf b$ 不能出现，因为中段只有一个 $\mathsf b$ 块。展开两个嵌套交换子，可把差写成
$$
\mathsf e=P_3-\mathsf c^3/6
=-\tfrac1{24}[\mathsf a,[\mathsf a,\mathsf b]]
 +\tfrac1{12}[\mathsf b,[\mathsf b,\mathsf a]].
\tag{4.5}
$$
第 3.2 节的精确对称性给出 $P_{-h}P_h=I$。比较四次项可得
$$
2P_4-\mathsf cP_3-P_3\mathsf c+\tfrac14\mathsf c^4=0,
\quad\text{即}\quad
P_4=\tfrac1{24}\mathsf c^4+\tfrac12(\mathsf c\mathsf e+\mathsf e\mathsf c).
$$
另一方面，把 $\mathsf c+h^2\mathsf e$ 用作一个固定的流导数算子，走时间 $h$。在时间泰勒公式中代入这个算子：一次项额外贡献 $h^3\mathsf e$，二次项额外贡献 $h^4(\mathsf c\mathsf e+\mathsf e\mathsf c)/2$，三次和四次项中含 $\mathsf e$ 的部分都超过四阶。故两个拉回的系数至四阶全部一致。

最后从（4.2）算出 $\mathsf e$ 的 Hamilton 函数。第一个嵌套交换子对应 $\{\{T,V\},V\}$，第二个对应 $\{\{V,T\},T\}$。由 $\{T,V\}=-v^{\mathsf T}g$，分别微分得
$$
\{\{T,V\},V\}=g^{\mathsf T}M^{-1}g,\qquad
\{\{V,T\},T\}=v^{\mathsf T}D^2V\,v.
$$
因此 $\mathsf e=\mathcal D_{X_{H_2}}$，$\mathsf c+h^2\mathsf e=\mathcal D_{X_{\widetilde H_h}}$。上述有限阶泰勒确实用于所需的精确流：修正向量场在状态和固定参数 $h$ 上一起光滑，对紧集可统一取小时间，时间五阶余项的界可不依赖 $h$。对各坐标函数应用系数比较即得（4.4）。

**例题 4.3（四次势能，一步抵消什么？）。** 取 $m=1,M=1,V(q)=q^4/4$，从 $(q,p)=(1,0)$ 出发。计算真能量在第一步的首个变化项，并用（4.3）观察该项怎样被抵消。

**解。** 式（3.4）给出
$$
q_1=1-h^2/2,\qquad
p_1=-\tfrac h2(1+q_1^3)=-h+\tfrac34 h^3+O(h^5).
$$
动能变化为 $h^2/2-3h^4/4+O(h^6)$，势能变化为 $-h^2/2+3h^4/8+O(h^6)$，所以 $H(q_1,p_1)-H(1,0)=-3h^4/8+O(h^6)$。式（4.3）在这里是 $H_2=q^2p^2/4-q^6/24$。其第一项增加 $h^2/4+O(h^4)$，第二项增加 $h^2/8+O(h^4)$。乘以 $h^2$，恰好抵消真能量变化的 $h^4$ 项。这个初值下修正能量单步变化是 $O(h^6)$；定理在任意紧集上保证的是数值流匹配到 $O(|h|^5)$，并不由这个特殊初值提高一般阶数。

## 4.3 误差可以小到什么时候？

**推论 4.4（留在紧集时的能量上界）。** 给定紧集 $K\subset\mathbb R^{2m}$。取充分小的固定正步长 $h$，令 $z_j=S_h^j(z_0)$。只要 $z_0,\dots,z_n$ 均在 $K$ 中，就有
$$
|H(z_n)-H(z_0)|
\le 2h^2\sup_{z\in K}|H_2(z)|+C_K n h^5.
\tag{4.6}
$$
特别地，对任意预先固定的 $c>0$，若满足 $nh\le c h^{-2}$ 和上述紧集条件，真能量变化为 $O(h^2)$。

**证明。** $\widetilde H_h$ 沿自己的精确流守恒，因为
$\nabla\widetilde H_h^{\mathsf T}J\nabla\widetilde H_h=0$。令 $\widehat z=\phi_{X_{\widetilde H_h}}^h(z)$。由（4.4），$\|S_h(z)-\widehat z\|\le c_K h^5$，且在充分小的步长下，这两点及它们之间的线段都在 $K$ 的一个固定紧邻域内。$\nabla\widetilde H_h$ 在这个邻域上一致有界。由中值估计，
$$
|\widetilde H_h(S_h(z))-\widetilde H_h(z)|
=|\widetilde H_h(S_h(z))-\widetilde H_h(\widehat z)|
\le C_K h^5.
$$
逐步相加，再从两端各移除 $h^2H_2$，得到（4.6）。若 $nh\le c h^{-2}$，则 $nh^5=(nh)h^4\le c h^2$。

**推论 4.5（增长势能给出所需的紧集）。** 再假设 $V(q)\to+\infty$ 当 $\|q\|\to\infty$。固定 $z_0$、$c>0$，则当 $h>0$ 足够小时，对所有 $nh\le c h^{-2}$，有 $|H(z_n)-H(z_0)|\le C h^2$，不必另加轨道留在紧集的假设。

**证明。** 由 $V$ 的增长与连续性，它有有限下界；正定动能和增长势能使 $H$ 的所有有限下水平集紧。设
$K=\{H\le H(z_0)+1\}$、$K'=\{H\le H(z_0)+2\}$。小步长时一步从 $K$ 出发必到 $K'$，因为 $S_h(z)\to z$ 在 $K$ 上一致，且 $H$ 在 $K$ 的紧邻域中一致连续。假若在指定时间之前的第 $j$ 步首次离开 $K$，那么第 $0$ 到第 $j$ 步都留在 $K'$。以 $K'$ 用（4.6）得到
$$
H(z_j)-H(z_0)\le (2\sup_{K'}|H_2|+c C_{K'})h^2<1
$$
（再取小 $h$），与离开 $K$ 矛盾。因此在所说的时间范围内都留在 $K$，再用（4.6）得结论。

固定步长至关重要：相邻步若用不同的 $h$，要相加的就不是同一个 $\widetilde H_h$ 的变化。即使所有步长都固定，推论也只证明这种时间尺度上的原能量接近，不保证相位接近，更不是一般光滑系统的任意长时间结论。

## 4.4 线性振子中，怎样连时间也配准？

取 $m=1,M=1,V(q)=\omega^2q^2/2$，$\omega>0$，此处 $p=\dot q$。第二章的计算说明，当 $0<|\omega h|<2$ 时，
$$
r_h=\sqrt{1-\omega^2h^2/4},\qquad
\theta_h=2\arcsin(\omega h/2)
$$
给出伸缩坐标 $(\omega r_h q,p)$ 中的单步转角 $\theta_h$。候选二次量
$G_h=\tfrac12(p^2+\omega^2 r_h^2 q^2)$ 的等值线正好是数值椭圆，但它产生的转动角速度为 $\omega r_h$，一般还不是所需的 $\theta_h/h$。因此要将 $G_h$ 乘以一个常数：

**命题 4.6（振子速度 Verlet 的精确修正流）。** 对 $0<|\omega h|<2$，定义
$$
\widehat H_h=\frac{\theta_h}{h\omega r_h}\,G_h,\qquad
\widehat H_0=H.
\tag{4.7}
$$
则 $\phi_{X_{\widehat H_h}}^h=S_h$，并且 $\widehat H_h=H+h^2H_2+O(h^4)$，余项在状态紧集上一致。

**证明。** 对 $G_h$，Hamilton 方程是 $\dot q=p,\ \dot p=-\omega^2 r_h^2 q$。令 $x=\omega r_h q,\ y=p$，得 $\dot x=\omega r_h y,\ \dot y=-\omega r_h x$，即第二章约定的顺时针正向转动。乘以（4.7）的系数后，时间 $h$ 恰转过 $\theta_h$，与数值矩阵同一；$h=0$ 时两者都是恒等步。令 $s=\omega h$。由第二章的展开与 $r_h^{-1}=1+s^2/8+O(s^4)$，
$$
\frac{\theta_h}{h\omega r_h}=1+\frac{s^2}{6}+O(s^4),\qquad
\frac{\theta_h r_h}{h\omega}=1-\frac{s^2}{12}+O(s^4).
$$
因此（4.7）的 $h^2$ 项是 $\omega^2 p^2/12-\omega^4 q^2/24$，与式（4.3）相同。

这给出振子的精确修正流，是因为伸缩之后可以直接读取整个线性更新及其转角；一般非线性势能不能照搬这一步。原能量与修正能量、原周期与修正周期是两对不同的量。在讨论更高阶修正及解析条件下的更久估计时，还可参见 [Hairer、Lubich 与 Wanner 关于 Störmer–Verlet 的论文](https://doi.org/10.1017/S0962492902000144)。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1（绕开交换子检查修正项）。** 在一维取 $M=1,V(q)=q^3/3$。对任意固定初值 $(q,p)$，直接将式（3.4）的两个整步分量展开到 $h^3$，再从 $\dot q=p,\ \dot p=-q^2$ 求真解的同阶展开。计算二者的三阶系数差，验证这正是 $X_{H_2}(q,p)$，其中 $H_2$ 由式（4.3）给出。只需小步局部流，不假设三次势能的轨道全局有界。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2（换谁走两个半步）。** 在（4.1）中改用 $\phi_{X_T}^{h/2}\circ\phi_{X_V}^{h}\circ\phi_{X_T}^{h/2}$，用式（4.5）求其匹配到四阶的 $H+h^2H_2^{\mathrm{pos}}$。在 $M=1,V(q)=\omega^2q^2/2$ 时，把 $H_2^{\mathrm{pos}}$ 与速度 Verlet 的 $H_2$ 比较；判断二者是否仅相差一个常数。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3（真正的周期势能）。** 取 $M=1$、$V(q)=\omega^2(1-\cos q)$，$\omega>0$。写出式（4.3）的修正项。虽然 $V$ 在直线上的下水平集可能无界，仍证明对任意固定初值及固定 $c>0$，在充分小的正固定步长下，所有 $nh\le c h^{-2}$ 的原能量变化至多为 $C h^2$。说明如何利用周期性取得与 $q$ 无关的单步误差界，并处理动量有界性。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4（精确匹配也可能不唯一）。** 对第 4.4 节的振子，固定 $0<h<2/\omega$。在正定对角二次式 $K_{a,b}(q,p)=(a p^2+b q^2)/2$（$a,b>0$）中，求全部使时间 $h$ 流等于 $S_h$ 的 $(a,b)$。若额外要求 $0<h\sqrt{ab}<\pi$，说明为什么只剩（4.7）。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5（一阶辛 Euler 的首项与能量）。** 对（4.1）改用 $L_h=\phi_{X_T}^h\circ\phi_{X_V}^h$。求修正函数 $H_1$（相差常数视为相同），使 $H+h H_1$ 的时间 $h$ 流与 $L_h$ 相差 $O(h^3)$。再证明若正固定步长的数值点留在一个固定紧集内，则对任意固定 $c>0$ 和 $nh\le c h^{-1}$，原能量变化至多为 $C h$。

</div>
