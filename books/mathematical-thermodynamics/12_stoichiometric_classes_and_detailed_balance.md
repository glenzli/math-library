# 第十二章　多条反应怎样共用一个自由能

有几条反应同时进行时，知道浓度不再变化，并不等于知道每条反应都停下了净流动。三条反应可能连成一圈，流入与流出在每种物质上相互抵消。本章研究一个条件更强、因而结构更清楚的模型：存在一个正浓度，使每一条正反向反应的速率都相等。在这个条件下，可以把各条反应贡献加到同一个自由能下降公式，并精确回答每组相同守恒总量对应多少个正平衡。

## 12.1 从速率写出自由能的导数

固定温度和体积，浓度向量为 $c=(c_1,\ldots,c_d)$。对于抽象的有限组可逆反应，记第 $r$ 条反应两边的非负整数计量向量为 $a_r,b_r$，净变化为 $s_r=b_r-a_r$。取质量作用速率
$$
u_r(c)=k_r^+c^{a_r},\qquad v_r(c)=k_r^-c^{b_r},\qquad
\dot c=\sum_r (u_r(c)-v_r(c))s_r,\qquad
c^a=\prod_i c_i^{a_i}. \tag{12.1}
$$
这里 $k_r^+,k_r^->0$，用相应单位保证 $u_r,v_r$ 都是浓度变化率。在非负边界，次数为零的因子定义为 $1$，所以右侧仍是多项式。假定存在所有分量均正的详细平衡参考态 $c^*$，即 $u_r(c^*)=v_r(c^*)$ 对每个 $r$ 都成立；它不必与给定初态具有相同的守恒总量。

令 $S=\operatorname{span}\{s_r\}_r$ 为化学计量子空间。每个 $\ell\in S^\perp$ 给一个守恒量 $\ell\cdot c$，而 $c(t)-c(0)$ 始终在 $S$ 中。定义相对自由能密度
$$
\mathscr H(c)=\sum_i\left[c_i\log(c_i/c_i^*)-c_i+c_i^*\right].
$$
对 $c_i=0$ 以连续极限定义该项。正象限内 $\nabla_i\mathscr H(c)=\log(c_i/c_i^*)$、$D^2\mathscr H(c)=\operatorname{diag}(1/c_i)$。

**命题 12.1（逐反应自由能耗散）。** 对正状态沿（12.1）的轨迹，
$$
-\frac{d}{dt}\mathscr H(c(t))
 =\sum_r (u_r-v_r)\log(u_r/v_r)\ge0 . \tag{12.2}
$$
等号当且仅当每条反应都分别达到详细平衡。

**证明。** 将 $u_r/v_r$ 在 $c^*$ 处的比值 $1$ 除去，有 $\log(u_r/v_r)=(a_r-b_r)\cdot\log(c/c^*)=-s_r\cdot\nabla\mathscr H(c)$。代入链式法则即得等式。对正数 $u,v$，$(u-v)(\log u-\log v)\ge0$，等号只在 $u=v$。因此总耗散为零意味着每条反应的净流量分别为零，而不只是它们的向量和为零。

定义对数平均 $L(u,v)=(u-v)/(\log u-\log v)$（$u=v$ 时令 $L(u,u)=u$）。平均值定理给 $L(u,v)\in[\min(u,v),\max(u,v)]$。式（12.1）还可写成
$$
\dot c=-\left(\sum_r L(u_r,v_r)s_r s_r^{\mathsf T}\right)\nabla\mathscr H(c). \tag{12.3}
$$
括号内的矩阵对称非负，在正状态下零空间正是 $S^\perp$：二次型为各 $(s_r^{\mathsf T}z)^2$ 的正权和。因此自由能只沿相容类下降，不改变正交方向上的守恒量。

## 12.2 每个有正组成的相容类恰有一个正平衡

**定理 12.2（正平衡存在、唯一与正解全局存在）。** 在详细平衡假设下，另设存在一个分量均正的守恒向量 $\ell\in S^\perp$。对任一初态 $c^0>0$，定义闭相容类
$$
\mathcal C=(c^0+S)\cap[0,\infty)^d.
$$
则 $\mathcal C$ 上的 $\mathscr H$ 有唯一极小点 $\bar c>0$。它是这个类中唯一的正平衡，并逐条满足详细平衡。由 $c^0$ 出发的解在所有有限时刻存在且保持正。

**证明。** 由于 $\ell\cdot c=\ell\cdot c^0$ 且所有 $\ell_i>0$，非负类的每个坐标都有上界，故 $\mathcal C$ 紧。各项 $t\log(t/c_i^*)-t+c_i^*$ 连续且在闭半轴严格凸：在正半轴二阶导数正，而穿过零端点的弦在内部也严格高于函数值。故存在唯一极小点。若该点有零分量，沿它到正态 $c^0$ 的可行线段作右差商，每个从零增加的分量给 $-\infty$ 的方向导数，其余分量的右导数有限，矛盾。因此 $\bar c>0$。在正点可以沿 $S$ 作双向小扰动，极小性给 $\nabla\mathscr H(\bar c)\in S^\perp$，于是每个 $u_r/v_r=1$。反过来，任意正平衡使（12.2）左边为零，也逐条详细平衡，等价于梯度垂直于 $S$，因此由凸性只能是 $\bar c$。

多项式常微分方程有唯一局部解。在解仍为正的时段内，守恒量将浓度限制在上述有界盒中。对坐标 $i$，每项负的速率贡献都含因子 $c_i$：正向消耗第 $i$ 项时 $a_{ri}\ge1$，逆向消耗时 $b_{ri}\ge1$。把其余有界因子吸收到 $C_i$，得 $\dot c_i\ge-C_i c_i$，所以 $c_i(t)\ge c_i^0e^{-C_i t}$。有限时不能到边界；由有界性与常微分方程延拓，解不会在有限时停止。

唯一的是**正**平衡，不是相容类中所有平衡；边界上的零浓度可以让一些反应全停。这也是为什么全局存在且有限时正不直接给出 $t\to\infty$ 时远离边界。

## 12.3 在远离边界的区域，下降可以量化

**推论 12.3（保持正下界时的指数收敛）。** 假设 $S\ne\{0\}$。若定理 12.2 的解在 $t\ge t_0$ 时所有浓度都不小于某个 $\delta>0$，则存在 $\kappa>0$ 使
$$
\mathscr H(c(t))-\mathscr H(\bar c)
 \le e^{-\kappa(t-t_0)}\big[\mathscr H(c(t_0))-\mathscr H(\bar c)\big].
\tag{12.4}
$$
因此浓度向 $\bar c$ 指数收敛。该正下界自动适用于相容类中足够贴近 $\bar c$ 的初态。这里不在没有正下界的条件下证明全局收敛。

**证明。** 取 $M$ 为相容类里各浓度的共同上界。对 $t\ge t_0$，由 $\delta$ 及紧致性，各 $u_r,v_r$ 统一不小于某个 $L_{\min}>0$。令 $\mathcal P_S$ 为到 $S$ 的欧氏正交投影，记 $\lambda_S>0$ 为 $\sum_r s_rs_r^{\mathsf T}$ 限制在 $S$ 上的最小特征值，由（12.3）有
$$
-\dot{\mathscr H}(c)\ge L_{\min}\lambda_S
       \|\mathcal P_S\nabla\mathscr H(c)\|^2 .
$$
由 Hessian 界 $D^2\mathscr H(c)\succeq M^{-1} I$，沿 $c$ 与 $\bar c$ 的线段展开得
$$
\mathscr H(\bar c)\ge \mathscr H(c)+\nabla\mathscr H(c)\cdot(\bar c-c)
        +\tfrac{1}{2M}\|\bar c-c\|^2.
$$
因 $\bar c-c\in S$，将右侧线性项与二次项配方，得到 $\mathscr H(c)-\mathscr H(\bar c)\le(M/2)\|\mathcal P_S\nabla\mathscr H(c)\|^2$。合并得（12.4），其中可取 $\kappa=2L_{\min}\lambda_S/M$。沿反向线段用 $\nabla\mathscr H(\bar c)\in S^\perp$ 又有 $\mathscr H(c)-\mathscr H(\bar c)\ge\|c-\bar c\|^2/(2M)$，给浓度结论。最后，一个足够低的紧子水平集必在 $\bar c$ 的一个正下界邻域内，否则由紧致性可得到另一个极小点；式（12.2）使该子水平集向前不变。

**例题 12.4（两组分直接可算）。** 对 $A\rightleftharpoons B$，守恒量是 $c_A+c_B$。若正、逆向常数为 $k_+,k_-$，就有 $\dot c_B=k_+(c_A+c_B)-(k_++k_-)c_B$；平衡处的恢复速率 $k_++k_-$ 可直接和推论的保守估计比较。更一般的详细平衡梯度结构可参阅 [Maas 与 Mielke（2020）](https://doi.org/10.1007/s10955-020-02663-4)。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**12.1** 对 $A\rightleftharpoons B$，固定起始正浓度与总浓度 $M$，求唯一正平衡和 $c_B(t)$。直接用两条速率核对（12.2）的符号。

</div>

<div data-mb-exercise="ch12-ex02">

**12.2** 对抽象的 $2A\rightleftharpoons B$，质量作用速率为 $k_+c_A^2$ 与 $k_-c_B$。找出正守恒向量，并用总量和速率常数给出闭式正平衡。

</div>

<div data-mb-exercise="ch12-ex03">

**12.3** 对三条一阶可逆边 $A\rightleftharpoons B\rightleftharpoons C\rightleftharpoons A$，沿环定义正向／逆向速率常数之比 $K_{AB},K_{BC},K_{CA}$。证明正详细平衡存在当且仅当三个比的乘积为一。若正向常数都是 $2$、逆向常数都是 $1$，浓度相同是否仍是平衡？

</div>

<div data-mb-exercise="ch12-ex04">

**12.4** 对链 $A\rightleftharpoons B\rightleftharpoons C$ 的两条一阶可逆边，计算 $\sum_r s_rs_r^{\mathsf T}$ 在化学计量子空间上的最小特征值。若所有速率常数 $\ge k_{\min}>0$，总浓度为 $M$，每个浓度保持 $\ge\delta>0$，给出式（12.4）可用的 $\kappa$。

</div>

<div data-mb-exercise="ch12-ex05">

**12.5** 形式反应 $A+B\rightleftharpoons 2B$ 取两个正速率常数。写出固定总浓度 $M>0$ 时 $c_B$ 的标量方程；说明同一个非负类中可以同时有边界平衡与正平衡，并判断正的内部初态在此例中的极限。

</div>
