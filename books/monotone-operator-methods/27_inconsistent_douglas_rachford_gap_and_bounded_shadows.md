# 第二十七章　两组凸约束根本不相交，分裂迭代还能恢复最近的一对点吗

第六章利用 Douglas–Rachford 反射分裂求两组约束的公共可行点。若交集为空，通常会看到迭代状态一直移动，不能再以状态变化趋于零为唯一目标。然而每一步的两个投影点仍然分别位于原来的两个凸集合中，其差向量具有几何意义。上一章说明牢固非扩张映射的跨步残差会收敛至最小位移向量，本章将其精确识别为两凸集合的最小间隙向量。尤其需要考虑两种不同情形：最近点对确实存在时，内部状态可能线性逃逸却留下有界投影；如果距离下确界根本不取到，则两组投影本身也不可能有有界子列。

## 27.1 两次反射与间隙集合

在实 Hilbert 空间 $H$ 中，取非空闭凸集 $A,B$。记 $P_A,P_B$ 为正交投影，$R_A=2P_A-I,R_B=2P_B-I$ 为反射映射。采用下列 Douglas–Rachford 顺序：
$$
 T=\frac12(I+R_B R_A).
$$
若 $x$ 是内部状态，定义两个影点
$$
 a(x)=P_Ax,\qquad b(x)=P_B(R_Ax).
$$
直接展开反射给
$$
 Tx=x-a(x)+b(x),\qquad
 (I-T)x=a(x)-b(x).
$$
这说明位移方向是从第二组约束的影点指向第一组约束的影点。若两影点相同，就给出公共可行点；如果它们不同，位移就是当前两影点的实际间隙。

**命题 27.1（牢固非扩张与几何下界）。** 映射 $T$ 牢固非扩张，且
$$
 \operatorname{ran}(I-T)\subset A-B,\qquad
 A-B=\{a-b:a\in A,\ b\in B\}.
$$

**证明。** 对闭凸集 $A$ 的投影，投影的变分不等式给
$$
 \|P_Ax-P_Ay\|^2\le\langle P_Ax-P_Ay,x-y\rangle.
$$
因此展开反射差的平方，
$$
 \|R_Ax-R_Ay\|^2
 =\|x-y\|^2+4\|P_Ax-P_Ay\|^2
           -4\langle P_Ax-P_Ay,x-y\rangle
 \le\|x-y\|^2 .
$$
同理 $R_B$ 非扩张，故其复合 $S=R_BR_A$ 非扩张。对 $T=(I+S)/2$，平行四边形恒等式给
$$
 \|Tx-Ty\|^2+\|(I-T)x-(I-T)y\|^2
 =\tfrac12\|x-y\|^2+\tfrac12\|Sx-Sy\|^2
 \le\|x-y\|^2 .
$$
这就是牢固非扩张形式。值域包含由 $a(x)\in A,b(x)\in B$ 及位移恒等式直接得出。证毕。

集合 $A-B$ 凸但不一定闭。令
$$
 C_{AB}=\overline{A-B},\qquad v_{AB}=P_{C_{AB}}(0),
 \qquad \delta=\|v_{AB}\|=\inf_{a\in A,b\in B}\|a-b\|.
$$
该向量存在且唯一，即使没有任何实际点对达到距离下确界。命题 27.1 只立即推出最小映射位移的长度至少为 $\delta$，还需要证明无需两个集合相交也能逼近该最小间隙。

## 27.2 利用正则化最近点对逼近间隙向量

**定理 27.2（最小位移就是几何间隙）。** 定义
$$
 v=P_{\overline{\operatorname{ran}(I-T)}}(0).
$$
对任意非空闭凸集 $A,B$，即使 $\delta$ 不取到，也有
$$
 v=v_{AB}.
$$

**证明。** 由包含关系，$\overline{\operatorname{ran}(I-T)}\subset C_{AB}$。只需证明 $v_{AB}$ 属于左边的闭集。

对 $\epsilon>0$，在 $A\times B$ 上最小化
$$
 F_\epsilon(a,b)=\|a-b\|^2+\epsilon(\|a\|^2+\|b\|^2).
$$
该函数范数强凸且强制有界子水平集，闭凸约束在乘积 Hilbert 空间中弱闭，函数弱下半连续。取有界极小化序列的弱收敛子列即可得到唯一最小点 $(a_\epsilon,b_\epsilon)$。

取任何固定的 $a\in A,b\in B$ 作比较，有
$$
 \delta^2\le \|a_\epsilon-b_\epsilon\|^2
 \le F_\epsilon(a_\epsilon,b_\epsilon)
 \le\|a-b\|^2+\epsilon(\|a\|^2+\|b\|^2).
$$
先令 $\epsilon\downarrow0$ 再对右侧点对取距离下确界，得到
$$
 \|a_\epsilon-b_\epsilon\|\longrightarrow\delta .
$$
由于 $a_\epsilon-b_\epsilon\in C_{AB}$，投影平方估计给 $a_\epsilon-b_\epsilon\to v_{AB}$ 的范数收敛。另外与一组固定点对比较，$F_\epsilon$ 在小 $\epsilon$ 时有共同上界，所以
$$
 \epsilon\|a_\epsilon\|\to0,\qquad \epsilon\|b_\epsilon\|\to0 .
$$

现在利用最小点的一阶变分条件。记 $N_A(a)=\{u:\langle u,c-a\rangle\le0\text{ 对所有 }c\in A\}$ 为法锥，$N_B$ 同理。在两个变量上分别沿约束线段微分，得到
$$
 u_\epsilon=b_\epsilon-a_\epsilon-\epsilon a_\epsilon
      \in N_A(a_\epsilon),\qquad
 w_\epsilon=a_\epsilon-b_\epsilon-\epsilon b_\epsilon
      \in N_B(b_\epsilon).
$$
由投影的变分刻画，令 $x_\epsilon=a_\epsilon+u_\epsilon$ 就有 $P_Ax_\epsilon=a_\epsilon$，所以
$$
 R_Ax_\epsilon=a_\epsilon-u_\epsilon
 =b_\epsilon+2w_\epsilon
   +\epsilon(a_\epsilon+2b_\epsilon).
$$
又因 $2w_\epsilon\in N_B(b_\epsilon)$，有 $P_B(b_\epsilon+2w_\epsilon)=b_\epsilon$。投影非扩张给
$$
 \|P_B(R_Ax_\epsilon)-b_\epsilon\|
 \le\epsilon\|a_\epsilon+2b_\epsilon\|\longrightarrow0 .
$$
因此
$$
 (I-T)x_\epsilon
 =a_\epsilon-P_B(R_Ax_\epsilon)\longrightarrow v_{AB}
$$
在范数中成立。故 $v_{AB}\in\overline{\operatorname{ran}(I-T)}$。由于这个闭集包含于 $C_{AB}$，且 $v_{AB}$ 是后者唯一的最小范数向量，自然也是前者的最小范数向量。证毕。

该证明不需要直接证明两个值域的闭包全部相同，只证明最近原点向量属于更小的闭值域就足以确定迭代漂移。特别保留了距离未达到的情形；否则将最近点对当成已存在会使这个定理失去重要的一部分。

正则化的证明还给出一个可核验的小量界。假设知道某个试探点对比较值 $F_\epsilon(a,b)\le C$，并且 $\delta$ 的值已知，则最小点满足
$$
 \|(a_\epsilon-b_\epsilon)-v_{AB}\|
 \le\sqrt{C-\delta^2},
 \qquad
 \epsilon\|a_\epsilon+2b_\epsilon\|
 \le\sqrt{5\epsilon(C-\delta^2)}.
$$
第二式由 $\epsilon(\|a_\epsilon\|^2+\|b_\epsilon\|^2)\le C-\delta^2$ 与 Cauchy–Schwarz 不等式得到。因此所构造的位移与真实最小向量之差至多两个右端之和。这个界指的是精确正则化最小点，未对一个任意近似最小点自动保证同一准确度。

## 27.3 不相容迭代也有明确的间隙极限

令 $x_{n+1}=Tx_n$，影点记为
$$
 a_n=P_Ax_n,\qquad b_n=P_B(R_Ax_n).
$$

**推论 27.3（间隙的强收敛）。** 对任意初值，都有
$$
 a_n-b_n=x_n-x_{n+1}\longrightarrow v_{AB},\qquad
 \|a_n-b_n\|\longrightarrow\delta,\qquad
 x_n/n\longrightarrow-v_{AB}.
$$
若 $A\cap B=\varnothing$，$T$ 没有不动点；当 $\delta>0$ 时，内部轨道线性逃逸。

**证明。** 命题 27.1 的牢固非扩张性允许直接应用定理 26.3 与定理 26.4，定理 27.2 已将其中的最小位移认定为 $v_{AB}$。再由影点恒等式得到全部所列极限。若 $Tx=x$，则 $a(x)=b(x)$，即给公共交点；反之任何交点都是 $T$ 的不动点。因此无交点时没有固定状态。若 $\delta=\|v_{AB}\|>0$，最后一个极限给 $\|x_n\|/n\to\delta$，所以逃逸是线性的。证毕。

这意味着对于不一致约束，不应要求内部状态始终有界才承认算法有用：它的影点之差可能正收敛到不可消去的最小间隙。下一节进一步判断影点自身的行为。

## 27.4 当最近点对确实存在

设 $(a_*,b_*)\in A\times B$ 达到距离 $\delta$，则 $a_*-b_*=v_{AB}$。而且 $P_A b_*=a_*$、$P_B a_*=b_*$，因为固定一方时该点对已最优。投影法锥关系成为
$$
 -v_{AB}\in N_A(a_*),\qquad v_{AB}\in N_B(b_*).
$$

**定理 27.4（有界影点与最近点对）。** 若最近点对存在，则任意初值的两组影点 $(a_n),(b_n)$ 都有界，其在乘积 Hilbert 空间中的全部弱聚点均为最近点对。若最近点对唯一，两组影点弱收敛到这一对；如果空间有限维，则此唯一性进一步给出范数收敛。

**证明。** 写 $v=v_{AB}$。对每个整数 $n\ge0$ 构造参考轨道
$$
 z_n=a_*-nv .
$$
由于 $-v\in N_A(a_*)$，有 $P_Az_n=a_*$。再由
$$
 R_Az_n=a_*+nv=b_*+(n+1)v
$$
和 $v\in N_B(b_*)$ 得 $P_B R_Az_n=b_*$。据迭代恒等式
$$
 Tz_n=z_n-a_*+b_*=z_n-v=z_{n+1}.
$$
所以这确实是一条精确的线性漂移轨道，而它的两组影点为固定点对。由 $T$ 非扩张，
$$
 \|x_n-z_n\|\le\|x_0-a_*\|.
$$
投影和反射非扩张，因此
$$
 \|a_n-a_*\|\le\|x_0-a_*\|,
 \qquad
 \|b_n-b_*\|\le\|x_0-a_*\|.
$$
这分别证明了两组影点有界。

取任意弱收敛子列 $(a_{n_j},b_{n_j})\rightharpoonup(\bar a,\bar b)$。集合 $A,B$ 闭凸，故皆弱闭，得到 $(\bar a,\bar b)\in A\times B$。由推论 27.3，$a_{n_j}-b_{n_j}$ 的强极限为 $v$，而弱极限为 $\bar a-\bar b$，故 $\bar a-\bar b=v$，它的范数为 $\delta$，因而该点对最近。

若最近点对唯一，那么有界序列的每个子列都可以再选一个弱收敛子列，且弱极限只能是 $(a_*,b_*)$。若原序列不弱收敛到它，则存在连续线性泛函将某个子列与该点对的读数隔开一个固定正量；这一子列的弱收敛子列会立即造成矛盾。故整个序列弱收敛。有限维中弱收敛等同于范数收敛，给最后结论。证毕。

上述证明在最近点对不唯一时只得到弱聚点最优性，没有将整个序列的弱收敛当作已证明的结论。进一步的全序列性质需要额外论证，不能只凭有界和所有聚点最优便直接推出。

例如两条平行且不相交的水平直线 $A=\{(s,0):s\in\mathbb R\}$、$B=\{(s,h):s\in\mathbb R\}$（$h>0$），$T$ 将状态沿竖直方向平移 $h$，但两组投影分别固定在最初横坐标处。内部变量明显无界，两个影点却立刻是一个最近点对。

## 27.5 当最近点对不存在

**推论 27.5。** 若 $A,B$ 的距离下确界不取到，则对任意初值，
$$
 \|a_n\|\longrightarrow+\infty,\qquad
 \|b_n\|\longrightarrow+\infty,
$$
尽管它们之差仍强收敛到 $v_{AB}$。

**证明。** 若 $(a_n)$ 的范数不趋于无穷，则有一条有界子列。由于 $a_n-b_n\to v_{AB}$，同一下标下的 $(b_n)$ 也有界；乘积空间反身，从而可再取弱收敛子列。利用闭凸集的弱闭性和位移的强极限，如定理 27.4 的证明，弱极限会是一个实际达到 $\delta$ 的点对，这与假设矛盾。故 $\|a_n\|\to\infty$，对 $b_n$ 完全同理。证毕。

这个结果甚至适用于 $\delta=0$ 的无交情形。比如在 $\mathbb R^2$ 中，令 $A=\mathbb R\times\{0\}$、$B=\{(s,t):t\ge e^{-s}\}$。后者是凸连续函数的上图，为非空闭凸集；它始终位于正高度，没有公共点，但沿 $s\to+\infty$ 可以使高度趋零，故 $\delta=0$ 而距离不取到。此时 $v_{AB}=0$，内部单步残差趋零，却不可能产生有界的影点子列或恢复一个最近点对。

关于无交集合中完整的弱收敛理论，可见 H. H. Bauschke 与 W. M. Moursi 的论文 [On the Douglas-Rachford algorithm](https://arxiv.org/abs/1604.04603)。本章集中在自足的最小位移识别、漂移参考轨道以及最近点对存在性与影点有界性的联系。

## 习题

<div data-mb-exercise="ch27-ex01">

**27.1** 在 $\mathbb R^2$ 中令 $A=\mathbb R\times\{0\}$、$B=\mathbb R\times\{h\}$（$h>0$）。直接算 $T$、$x_n$、$a_n,b_n$ 和最小位移向量。说明内部状态与影点的行为为何不同。

</div>

<div data-mb-exercise="ch27-ex02">

**27.2** 在任意 Hilbert 空间中取 $A=\{a\}$、$B=\{b\}$ 且 $a\ne b$。直接计算两次反射和迭代轨道，核对位移及最近点对的结论。

</div>

<div data-mb-exercise="ch27-ex03">

**27.3** 取 $A=\mathbb R\times\{0\}$、$B=\{(s,t):t\ge e^{-s}\}$。证明两个集合闭凸且不相交，距离下确界为零而未达到；由推论 27.3 和 27.5 判断间隙、影点与内变量平均速度的行为。

</div>

<div data-mb-exercise="ch27-ex04">

**27.4** 在平面中令 $A=\mathbb R\times\{0\}$、$B=\{(0,h)\}$（$h>0$）。计算 $T$ 的解析表达，求任意初值的轨道与两组影点，并核对唯一最近点对的收敛结论。

</div>

<div data-mb-exercise="ch27-ex05">

**27.5** 某两闭凸集的距离 $\delta=2$，对 $\epsilon=1/100$ 存在试探点对，其距离为 $21/10$，两点平方范数之和为十。根据定理 27.2 的定量说明，给出正则化最小点的间隙向量差以及所构造映射位移的误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第二十七章)
