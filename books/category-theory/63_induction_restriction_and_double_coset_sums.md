# 第六十三章：限制、诱导与双陪集求和

让一个较大的群搬运一个小群的集合，得到的并不是许多毫无关系的副本：副本怎样排列由陪集决定，同一副本内原有的作用仍然保留。反过来，只让大群中的一部分群元行动，原来连在一起的轨道又会裂开。本章用一个商集合写清这两步，再说明它们一道做时，究竟在哪些子群处重新接合。

## 63.1 从小群的集合延伸作用

固定有限群 $G$ 和子群 $H\le G$。记 $G\text{-}\mathbf{FinSet}$ 为有限左 $G$-集与等变映射的范畴，$\operatorname{Res}_H^G$ 表示只保留 $H$ 的作用。对有限左 $H$-集 $X$，定义
$$
 \operatorname{Ind}_H^G X=G\times_H X=(G\times X)/{\sim},
 \qquad (gh,x)\sim(g,hx)\quad(g\in G,\ h\in H,\ x\in X).
 \tag{63.1}
$$
等价类写作 $[g,x]$。这个等价关系是右 $H$-作用 $(g,x)\cdot h=(gh,h^{-1}x)$ 的轨道关系；左 $G$-作用 $u[g,x]=[ug,x]$ 与之相容。映射 $[g,x]\mapsto gH$ 将它分成陪集纤维。每个陪集选定一个代表 $g$ 后，$x\mapsto[g,x]$ 是从 $X$ 到该纤维的双射，更换代表会重标记纤维中的点。

**命题 63.1（左伴随）。** 给定有限 $H$-集 $X$ 和有限 $G$-集 $Y$，有自然双射
$$
 \operatorname{Hom}_G(\operatorname{Ind}_H^G X,Y)
 \simeq \operatorname{Hom}_H(X,\operatorname{Res}_H^G Y).
 \tag{63.2}
$$
**证明。** 将 $G$-映射 $F$ 送到 $x\mapsto F([1,x])$。对 $h\in H$，由 $[1,hx]=[h,x]=h[1,x]$，这个映射等变。反过来，给 $H$-映射 $f$，令 $F([g,x])=g f(x)$；等变性使两种代表 $(gh,x)$、$(g,hx)$ 的值相同。两个构造互逆，因为任意 $[g,x]$ 都是 $g[1,x]$。在任一端先复合等变映射，与先用双射再复合的结果相同，这就给出自然性。$\square$

诱导把不交并送到不交并，因而延拓为 $A(H)\to A(G)$ 的阿贝尔群同态。对 $J\le H$，映射 $[g,hJ]\mapsto ghJ$ 给出 $\operatorname{Ind}_H^G(H/J)\simeq G/J$，其逆为 $gJ\mapsto[g,J]$；对代表的选择，两边都由 (63.1) 保证不变。

## 63.2 改用另一个子群，轨道在哪里断开

再取子群 $K\le G$。对每个双陪集 $KgH\in K\backslash G/H$ 固定一个代表 $g$。记 $X_g$ 为底集仍是 $X$ 的集合，赋予如下扭转作用：
$$
 K_g=K\cap gHg^{-1},\qquad
 k\cdot_g x=(g^{-1}kg)x\quad(k\in K_g,\ x\in X).
 \tag{63.3}
$$
$X_g$ 是一个 $K_g$-集。下标 $g$ 明确记录使用哪一个陪集代表来识别纤维；不能把所有这些作用都看成 $X$ 原先未经改变的 $H$-作用。

**定理 63.2（双陪集分解）。** 有如下有限 $K$-集同构：
$$
 \operatorname{Res}_K^G\operatorname{Ind}_H^G X
 \simeq \coprod_{KgH\in K\backslash G/H}
       \operatorname{Ind}_{K_g}^K X_g .
 \tag{63.4}
$$
**证明。** 投影到 $G/H$ 后，$K$ 在底集的轨道正是双陪集；代表点 $gH$ 的稳定子是 $K_g$。该轨道上方，从 $K\times_{K_g}X_g$ 发出的映射 $[k,x]\mapsto[kg,x]$ 与商关系相容，因为对 $u\in K_g$ 有 $[kug,x]=[kg,(g^{-1}ug)x]$。它覆盖整个轨道上的纤维：若陪集为 $kgH$，用 (63.1) 可选 $kg$ 作第一坐标代表。若 $[kg,x]=[k'g,x']$，则 $u=k'^{-1}k\in K_g$，且 $x'=(g^{-1}ug)x$，所以两个来源本来就等价。各块拼起来得到所求同构。更换 $g$ 会改写单个块的坐标，但其像仍是同一底轨道的逆像。$\square$

例如 $G=S_3$，$H$ 由一个换位生成，$K$ 由一个三循环生成。$K$ 在三点集 $G/H$ 上传递，且 $K\cap H=1$，所以 (63.4) 只有一个块：$\operatorname{Res}_K^G\operatorname{Ind}_H^G X$ 是 $|X|$ 个自由 $K$-轨道。具体地，每个陪集的 $K$-稳定子同时是 $K$ 与 $H$ 的某个共轭的子群，阶分别整除 $3$ 与 $2$；所以轨道大小为 $3$，正好用完整个底集。

## 63.3 直积怎样穿过诱导

**命题 63.3（投影公式）。** 对有限 $H$-集 $X$ 与有限 $G$-集 $Y$，给两个直积都用对角作用，则
$$
 \operatorname{Ind}_H^G(X\times\operatorname{Res}_H^G Y)
 \simeq (\operatorname{Ind}_H^G X)\times Y .
 \tag{63.5}
$$
**证明。** 映射为 $[g,(x,y)]\mapsto([g,x],gy)$。把 $(gh,(x,y))$ 改用 $(g,(hx,hy))$ 表示，右边两个坐标都不变，所以映射良定义。其逆将 $([g,x],z)$ 送到 $[g,(x,g^{-1}z)]$。若采用另一代表 $(gh,h^{-1}x)$ 来表示 $[g,x]$，逆像改写成 $[gh,(h^{-1}x,h^{-1}g^{-1}z)]$，仍表示同一点。两个映射互逆，直接代入也可见都等变。$\square$

这并不是诱导保持任意两个 $H$-集的直积。例：$H=1$、$G=C_2$，两个单点的直积诱导后只有两个点，先把两个单点分别诱导再取直积却有四个点。修正来自 (63.5) 中的 $Y$ 已经是完整的 $G$-集，只是暂时限制后带入左边。下一章另造一个用陪集的乘积来搬运 $X$ 的函子，它保持有限直积。

## 练习

[查看本章答案](SOLUTIONS.md#第六十三章)

<div data-mb-exercise="ct-63-1">

**练习 63.1.** 若 $J\le H\le G$，对任意有限 $J$-集 $X$ 构造 $\operatorname{Ind}_H^G\operatorname{Ind}_J^H X$ 到 $\operatorname{Ind}_J^G X$ 的自然等变双射，并写出逆映射。

</div>

<div data-mb-exercise="ct-63-2">

**练习 63.2.** 令 $G=S_3$，$H=K=\langle(12)\rangle$。用双陪集分解计算 $\operatorname{Res}_H^G\operatorname{Ind}_H^G X$，分别取 $X$ 为一个固定点和一个自由的 $H$-轨道。

</div>

<div data-mb-exercise="ct-63-3">

**练习 63.3.** 固定子群 $L\le G$，给出 $\operatorname{Ind}_H^G X$ 的 $L$-固定点数按底集 $G/H$ 上的固定陪集求和的公式。解释为什么换一个陪集代表不会改变该项。

</div>

<div data-mb-exercise="ct-63-4">

**练习 63.4.** 对 $J\le H\le G$，记 $e_{[J]_H}^{H}$、$e_{[J]_G}^{G}$ 为第六十二章中对应于 $J$ 在各自群中的共轭类的有理原始幂等元。证明
$$
 \operatorname{Ind}_H^G(e_{[J]_H}^{H})=[N_G(J):N_H(J)]e_{[J]_G}^{G},
$$
其中 $N_H(J)=H\cap N_G(J)$。

</div>

<div data-mb-exercise="ct-63-5">

**练习 63.5.** 若 $H\trianglelefteq G$ 正规，用 (63.4) 写出 $\operatorname{Res}_H^G\operatorname{Ind}_H^G X$ 的分解，明确每块的 $H$-作用。选一个 $H$ 在 $G$ 的中心中的例子，说明这时可以去掉共轭扭转，但仍要保留多份副本。

</div>
