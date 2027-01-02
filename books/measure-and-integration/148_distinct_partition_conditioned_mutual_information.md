# 第一百四十八章　精确约束下分拆区域的互信息与总相关量

前章证明每个固定主体区域的条件律相对于原 Gibbs 区域的相对熵趋向有限常数。但是整个 Gibbs 配置在精确固定部件数与能量后，概率质量被集中到一个概率量级为 $t^2$ 的事件上，全配置的相对熵发散。本章将这一代价分解为各块各自的分布改变和跨块依赖，得到互补两块互信息的精确发散常数，并区分仍有宏观未观测区域时有限的局部跨块互信息。

## 148.1 全配置相对熵与总相关量的分解

沿用 $t\downarrow0$、$b\to b_0$、中心约束 $E_t=\{K=k,X=n\}$、$c_t\to0$ 的 Gibbs 模型。记全独立产品律为 $P_t$，条件全配置律为 $Q_t=P_t(\cdot\mid E_t)$。由于 $P_t(E_t)>0$（第135章局部极限），精确密度是 $\mathbf1_{E_t}/P_t(E_t)$。所以

$$
D_{\rm KL}(Q_t\Vert P_t)=-\log P_t(E_t)
=2\log(1/t)+\log(2\pi)+\tfrac12\log\det\Sigma+o(1),
$$

其中 $\Sigma=\int_0^\infty e(x)e(x)^Tq_{b_0}(x)dx$，用 $P_t(E_t)\sim t^2/(2\pi\sqrt{\det\Sigma})$。系数2来自两个不同的格缩放 $\sqrt t$ 与 $t^{3/2}$ 的单格体积 $t^2$，并非仅由约束个数确定。

将全部索引划为有限个不交块 $I_{1,t},\ldots,I_{r,t}$，写原边缘 $P_{i,t}$ 与条件边缘 $Q_{i,t}$。原 Gibbs 独立性给 $P_t=\bigotimes_iP_{i,t}$；条件律通常不再独立。定义总相关信息量

$$
\mathcal T_{r,t}=D_{\rm KL}\left(Q_t\middle\Vert\bigotimes_{i=1}^r Q_{i,t}\right).
$$

对于 $r=2$ 它就是两个配置块在条件概率下的互信息。此处全配置几乎必为有限成功集合（因所有成功率可求和），而条件事件中所有部件均不超过 $n$，所以 $Q_t$ 支持有限。原产品律对任意固定有限成功集合有严格正概率（有限个成功率之积乘其余失败率的无限乘积；最后一积严格正，因为所有失败率均非零且成功率可求和），故在条件支持上的相应密度比具有明确定义。直接将对数比拆开并对 $Q_t$ 积分，

$$
\log\frac{Q_t(\omega)}{\prod_iP_{i,t}(\omega_i)}
=\log\frac{Q_t(\omega)}{\prod_i Q_{i,t}(\omega_i)}
+\sum_i\log\frac{Q_{i,t}(\omega_i)}{P_{i,t}(\omega_i)}.
$$

得到精确恒等式

$$
\boxed{-\log P_t(E_t)=\mathcal T_{r,t}
+\sum_{i=1}^rD_{\rm KL}(Q_{i,t}\Vert P_{i,t}).}
$$

该恒等式将全配置的相对熵分解为块间的总相关量和各块边缘相对熵之和。

## 148.2 互补区域互信息的发散渐近

先取第146章主体区 $I_t$ 和其余 $J_t$，缩放协方差极限分别为 $A,B$，$\Sigma=S=A+B$。两区域各含一个固定正长度温度区间，故前章第5节允许两个方向分别求边缘相对熵：

$$
\begin{aligned}
D_{\rm KL}(Q_{I,t}\Vert P_{I,t})
&\to\tfrac12(\log(\det S/\det B)-\operatorname{Tr}(S^{-1}A)),\\
D_{\rm KL}(Q_{J,t}\Vert P_{J,t})
&\to\tfrac12(\log(\det S/\det A)-\operatorname{Tr}(S^{-1}B)).
\end{aligned}
$$

取两式之和，迹的贡献 $\operatorname{Tr}(S^{-1}(A+B))=2$。代入第1节的精确分解，得

$$
\boxed{\mathcal T_{2,t}=
2\log(1/t)+\log(2\pi e)+\frac12\log\frac{\det A\det B}{\det S}+o(1).}
$$

因为第146章条件块协方差 $C=(A^{-1}+B^{-1})^{-1}=A S^{-1}B$，行列式比恰为 $\det C$。于是常数为 $\log(2\pi e)+\frac12\log\det C$，即二维中心高斯的微分熵（由密度公式积分其负对数即可算得）。这个结论说明，互补两个配置块的互信息以 $2\log(1/t)$ 发散，而各边缘相对熵趋于有限常数。

## 148.3 互补区域的互信息与整数约束分配的熵

令两个配置分别为 $\mathcal O_I,\mathcal O_J$，并令 $W_I=(K_I,X_I)$、$W_J=(K_J,X_J)$。在条件事件中 $W_J=(k,n)-W_I$，所以两个块各自都能确定 $W_I$（后者通过总目标减去自己的整数和）。

更具体地，对于条件概率为正的分配值，给定 $W_I=w$ 且 $E_t$ 后，原 $I,J$ 独立性表明，两个配置在该附加条件下仍是乘积：每块分别条件于其整数和值，互补块条件值为 $(k,n)-w$。记条件整数和质量为 $\pi_t(w)=Q_t(W_I=w)$。对条件支持上的一对配置 $(i,j)$，设其对应 $W_I=w$，则

$$
Q_t(i,j)=\pi_t(w)Q_{I,t}(i\mid W_I=w)Q_{J,t}(j\mid W_J=(k,n)-w).
$$

两边缘乘积的对应值为同一对条件概率的乘积乘 $\pi_t(w)^2$，因此互信息的对数密度比恰为 $-\log\pi_t(w)$。取条件期望得到精确关系

$$
\boxed{\mathcal T_{2,t}=H(W_I\mid E_t)
=-\sum_w\pi_t(w)\log\pi_t(w).}
$$

代第2节，便得到整数块和的离散 Shannon 熵展开

$$
H(W_I\mid E_t)=2\log(1/t)+\log(2\pi e)+\tfrac12\log\det C+o(1).
$$

其渐近式包含连续高斯微分熵与 $-\log(t^2)$ 对应的格体积修正项。这也表明不仅条件中心极限定理成立，整数块和的熵也具有相容极限；后者并不能从弱收敛本身直接推断。本节通过精确熵分解和前章的统一密度收敛获得该展开，无需将连续极限密度直接代入原离散熵。

## 148.4 有限多区域的总相关量

将温度半轴分割为固定有限个区间（端点的归属固定），每块含正长度区间，最后一块允许无穷尾。相应索引集取整数格点。令各块缩放协方差极限为

$$
A_i=\int_{\text{第 }i\text{ 块}}e(x)e(x)^Tq_{b_0}(x)dx,
\qquad S=\sum_{i=1}^r A_i .
$$

$r\ge2$，每块 $A_i\succ0$，因为非零仿射函数在任意正长度区间上的平方积分严格正，权重亦正；相应补协方差 $S-A_i\succ0$。按前章推广，每个条件边缘相对熵极限为

$$
D_i=\tfrac12\left[\log\frac{\det S}{\det(S-A_i)}
-\operatorname{Tr}(S^{-1}A_i)\right].
$$

第1节精确链式分解给 $\mathcal T_{r,t}$ 的发散常数；利用 $\sum_i\operatorname{Tr}(S^{-1}A_i)=2$，整理为

$$
\boxed{\mathcal T_{r,t}=2\log(1/t)+\log(2\pi e)
+\frac12\log\left[\frac{\prod_i\det(S-A_i)}{(\det S)^{r-1}}\right]+o(1).}
$$

因此，固定有限块数的变化不改变主发散项的系数；它只改变有限的常数项。这里 $r$ 固定，各块宽度固定；若数目随 $t$ 增大或某块宽度趋于零，则局部极限的一致常数、协方差正定性及误差求和都须重新分析。

## 148.5 含宏观未观测区域时的有限互信息极限

取两个不相交固定温度区域 $I,J$，各含至少一段固定正长度区间，均为有限个区间的并（可含尾区），并假设剩余区域 $U$ 也含至少一段固定正长度区间。令三块协方差极限为 $A,B,C_0\succ0$、$S=A+B+C_0$。考察条件律下两个配置块的互信息 $\mathcal I_t(I;J\mid E_t)$（在条件概率下定义，并非说把事件本身视为随机变量）。原配置律 $P_{IJ,t}=P_{I,t}\otimes P_{J,t}$，所以只对这两个块作第1节相同的对数拆分，得到

$$
\mathcal I_t(I;J\mid E_t)=
D_{\rm KL}(Q_{IJ,t}\Vert P_{IJ,t})
-D_{\rm KL}(Q_{I,t}\Vert P_{I,t})
-D_{\rm KL}(Q_{J,t}\Vert P_{J,t}).
$$

三个观测集合 $I\cup J,I,J$ 及各自补集均满足前章的局部极限条件，因此将各相对熵的极限常数代入，所有迹贡献恰相消，得有限极限

$$
\boxed{\lim_{t\downarrow0}\mathcal I_t(I;J\mid E_t)
=\frac12\log\frac{\det(A+C_0)\det(B+C_0)}
{\det S\det C_0}.}
$$

它严格正。事实上记 $H_s=C_0+sA$，对 $0\le s\le1$ 有 $H_s\prec H_s+B$。正定矩阵求逆严格反序，故 $H_s^{-1}-(H_s+B)^{-1}\succ0$，与 $A\succ0$ 相乘取迹严格正。利用行列式对数导数公式，

$$
\begin{aligned}
\log\frac{\det(A+C_0)\det(B+C_0)}{\det S\det C_0}
=\int_0^1\operatorname{Tr}\left[
(H_s^{-1}-(H_s+B)^{-1})A\right]ds>0.
\end{aligned}
$$

这说明宏观两块之间即使还有宏观未观测部分吸收剩余的约束波动，仍存在非零的依赖，但它不再发散。若固定正定的 $A,B$，并令 $C_0$ 在正定矩阵内趋于零矩阵，上面的有限常数会发散；真正互补两块情形应使用第2节含 $t$ 的整数约束公式，而不能直接代入奇异协方差。

## 148.6 习题

<div data-mb-exercise="ch148-ex01">

证明整个条件配置的相对熵精确等于 $-\log P_t(E_t)$，并推导其渐近及任意有限块划分下的总相关链式分解。

</div>

<div data-mb-exercise="ch148-ex02">

利用第147章的两个边缘相对熵的极限常数，计算互补两块互信息的发散率与常数，并证明该常数等于条件二维高斯的微分熵。

</div>

<div data-mb-exercise="ch148-ex03">

证明两个互补配置块在给定其共享约束分配 $W_I$ 后条件独立，并由此严格导出互信息恰为 $H(W_I\mid E_t)$ 及其离散熵展开。

</div>

<div data-mb-exercise="ch148-ex04">

对固定有限个温度块推导总相关信息发散的常数项，并说明为何迹贡献不随块数线性增长。

</div>

<div data-mb-exercise="ch148-ex05">

当两个观测块之外还剩一个正宽度宏观区域时，由三个相对熵极限推导其条件互信息的有限闭式，并用正定矩阵行列式比较证明该常数严格正。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十八章)
