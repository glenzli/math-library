# 第十八章　度量图的有限调和态射与 Jacobian 推拉

将一根折线从一张图送到另一张图时，边长可能缩放，几根不同的边也可能映到同一段。若只数点的原像，沿着目标边走到一个交叉口时，数目往往突然改变。加上沿边的斜率重数以后，真正需要检验的是：在源点上，朝目标的每个出口出发，能分到的总重数是否一致。本章从这个局部条件推出全图统一的次数；再证明折线主除子在推、拉两种方向都相容，并用同一对边算子说明 Jacobian 上的两个映射为何互为实线性伴随。

## 18.1　在目标顶点的每一个方向称一次重

本章的 $\Gamma,\Delta$ 都是有限、连通、至少含一条边的紧度量图。选取有限图模型；细分后可取每条边的两个端点不同。称连续映射 $\varphi:\Gamma\to\Delta$ **有限且整斜率**，若有合适的有限模型，使每条源边 $e$ 线性地映到一整条目标边 $\bar e$，边内部一一对应，按弧长计算的扩张倍数为正整数
$$
n_e=\frac{\ell_\Delta(\bar e)}{\ell_\Gamma(e)}.
$$
因此没有折为一点的源边；允许一条目标边有多条源边映上去。用 $T_p\Gamma$ 表示从点 $p$ 出发的切方向集合。每个方向 $\eta$ 沿 $\varphi$ 映到 $q=\varphi(p)$ 的一个方向，记成 $\varphi(\eta)$；源方向的倍数 $n_\eta$ 由贴着 $p$ 的边段确定。

**定义 18.1（调和性）。** 有限整斜率映射称为调和，若在任一点 $p$，对任意目标方向 $\nu\in T_q\Delta$，总和
$$
\sum_{\eta\in T_p\Gamma:\,\varphi(\eta)=\nu} n_\eta
$$
与 $\nu$ 无关。其共同值 $d_p(\varphi)$ 称为局部次数。源点至少有一个方向且倍数为正，所以共同值必为正；特别地，目标的每个方向都有源方向给它贡献。边内部无转折时，两个相反方向的贡献都是该边的倍数。因而调和性只需要在所选模型的顶点检查，而且不受进一步细分影响。

**命题 18.2（全局次数）。** 有限调和态射必满射；对任意 $q\in\Delta$，有限和 $\sum_{\varphi(p)=q}d_p(\varphi)$ 都等于同一个正整数，记为 $\deg\varphi$。

**证明。** $\varphi$ 的像在每个命中点附近包含所有目标方向的一小段，所以是开集；又由紧性，它在连通的 $\Delta$ 中闭，所以满射。目标边内部的纤维总重数是覆盖那条边的全部源边的 $n_e$ 之和。在端点 $q$，按该边在 $q$ 的方向，分别利用每个 $p$ 的调和性，再对 $p$ 求和，恰给同一个边倍数之和。两个相邻边因此在共用顶点给同样的总重数；沿有限连通图传递，各处都相同。$\square$

例如把两个圆在一点连成「8」字，各圆等长地映到同一目标圆。公共点有四个方向，在目标的两个方向上分别得到两个倍数一的贡献，因此局部次数为二。目标一般点有两个源点，各重一。分类时不能用「每个点都恰有两个原像」代替次数二。

## 18.2　为什么主除子在两个方向都能搬动

沿用[第十六章的号法](16_metric_graph_divisors_and_abel_jacobi_theorem.md)：整斜率的分段线性实函数 $h$ 的主除子在 $p$ 的系数为 $-\sum_{\eta\in T_p\Gamma}\partial_\eta h(p)$，斜率总是向外读。对点除子定义
$$
\varphi^*((q))=\sum_{\varphi(p)=q}d_p(\varphi)(p),
\qquad
\varphi_*((p))=(\varphi(p)),
$$
再按整数线性延拓。推前不带 $d_p$，而拉回带；这个不同的放置使得推前保持次数、拉回把次数乘 $\deg\varphi$。同样在每个点除子上，$\varphi_*\varphi^*$ 恰好是乘 $\deg\varphi$。

**定理 18.3（折线与主除子）。** 设 $\varphi$ 有限调和。对于目标上的整斜率折线 $g$ 和源上的整斜率折线 $h$，有
$$
\begin{aligned}
\varphi^*\operatorname{div}(g)&=\operatorname{div}(g\circ\varphi),\\
\varphi_*\operatorname{div}(h)&=\operatorname{div}(\operatorname{Tr}_\varphi h),
\qquad
(\operatorname{Tr}_\varphi h)(q)=
 \sum_{\varphi(p)=q}d_p(\varphi)h(p).
\end{aligned}
$$
其中 $\operatorname{Tr}_\varphi h$ 仍是连续整斜率折线。

**证明。** 合成函数沿 $\eta$ 的斜率为 $n_\eta\,\partial_{\varphi(\eta)}g(q)$。在同一个目标方向上分组后，$n_\eta$ 总和是 $d_p(\varphi)$，取所有方向斜率和的负号，得到第一式。对迹函数，可把 $h$ 的转折点及其像都加进模型，必要时也细分其他原像边。目标边内部，各逆向分支按源弧长的速度为 $1/n_e$，因此迹的这一项的斜率是源斜率乘 $1/n_e$ 再乘权 $n_e$，正好回到源斜率。走到目标顶点时，沿某个目标方向汇聚到 $p$ 的各分支权总和正是 $d_p(\varphi)$，因而迹在该点连续。这个方向的迹斜率为对应全部源方向上的 $h$ 斜率之和，仍是整数。最后对目标所有方向取负和，每个源方向恰好被数一次，正是推前主除子在该点的系数。$\square$

所以推前、拉回分别由零次除子和主除子取商，诱导 $J(\Gamma)\to J(\Delta)$ 和 $J(\Delta)\to J(\Gamma)$。尤其 $\varphi_*\varphi^*=(\deg\varphi)\operatorname{id}$ 在目标 Jacobian 上成立。这不意味着每个映射都双射：有限度数可以留下非零的挠核。

## 18.3　实环流上的伴随与圆的计算

在模型中为两图的边选定定向。令 $P_1e=\varepsilon_e\bar e$，其中 $\varepsilon_e$ 记录源边定向的像与目标边的所选定向是否一致。对目标边 $u$ 定义
$$
Q_1u=\sum_{\bar e=u}\varepsilon_e n_e e.
$$
$P_1$ 与按原像不带重数推前的顶点边界相容；$Q_1$ 与带局部次数的顶点拉回相容。这第二句可直接取 $\partial Q_1u$ 检验：在目标起点之上的每个源顶点，边界项为指向 $u$ 的那些源边倍数之负和，即 $-d_p(\varphi)$；在终点之上，参数的方向反转，系数成为 $+d_p(\varphi)$。所以两算子都保持各自方向上的实环流与整数环流。

给边向量用第十六章的长度内积。由于 $n_e\ell_\Gamma(e)=\ell_\Delta(\bar e)$，对一对边基元比较内积即知 $P_1,Q_1$ 互为伴随。它们既把环流送入环流，也把环流的正交补送入正交补：若 $v$ 与源环流都正交，则 $\langle P_1v,z\rangle=\langle v,Q_1z\rangle=0$ 对所有目标环流 $z$ 成立，另一个方向同理。因此它们与环流正交投影交换。给定零次除子，先取一条边界为它的整数边链，再投影为 Abel–Jacobi 类；这一交换恰好说明，商环面上的两映射是从环流格的 $P_1,Q_1$ 降下来的，和命题 18.3 得出的除子推拉一致。除子的支撑若在边内部，细分到包含这些点即可，模型不变性由第十六章保证。

**例 18.4（坡度与绕行次数不是同一个数）。** 设两个圆的周长为 $L,M$，弧长坐标记 $\mathbb R/L\mathbb Z$ 和 $\mathbb R/M\mathbb Z$。若正整数 $n,m$ 满足 $nL=mM$，则 $\varphi([t])=[nt]$ 每点斜率为 $n$，纤维有 $m$ 个点，因此 $\deg\varphi=nm$。以同样的弧长坐标识别 Jacobian，推前为 $[x]\mapsto[nx]$，而拉回为 $[y]\mapsto[my]$：比较 $y$ 与零的原像可以逐对写成 $(y+jM)/n$ 与 $jM/n$，其差是 $y/n$，每对再带权 $n$，共有 $m$ 对。等式 $mM=nL$ 同时保证两个公式不依赖坐标代表。

有关度量图有限调和态射的背景，可参见 [Amini、Baker、Brugallé 与 Rabinoff, *Lifting harmonic morphisms I*](https://arxiv.org/abs/1303.4812)。本章只讨论没有压缩边的紧度量图，不引入代数曲线的提升结论。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 用折叠 $\varphi:[0,2]\to[0,1]$、$\varphi(t)=|t-1|$ 求局部次数、总次数及两端点的拉回，并用 $g(s)=s$ 直接核查主除子拉回的符号。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 映射 $\psi:[0,3]\to[0,4]$ 先在 $[0,2]$ 取 $\psi(t)=t$，再在 $[2,3]$ 取 $\psi(t)=2+2(t-2)$。指出调和性在哪个点失败，并计算 $g(s)=s$ 合成后在该点的主除子系数。为什么这不能通过对目标两个端点作带权拉回取得？

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 沿用练习 18.1 的折叠，令 $h(t)=\max(0,t-1)$。逐点算出 $\operatorname{Tr}_\varphi h$，核对两边主除子，包括只有一个原像的目标点。

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 设 $\varphi:\mathbb R/6\mathbb Z\to\mathbb R/4\mathbb Z$ 由 $[t]\mapsto[2t]$ 给出。求总次数、两个 Jacobian 映射和拉回的核；用复合验证次数乘法。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 对有限调和态射 $\Gamma\xrightarrow{\varphi}\Delta\xrightarrow{\psi}\Omega$，证明复合仍有限调和，求局部次数与总次数。由点除子定义验证两种推拉遵循相应的复合顺序。

</div>

[查看本章习题解答](SOLUTIONS.md#第十八章)
