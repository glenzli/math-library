# 第四十七章　联合对角化的残差，能保证方向离真值多远

在第四十六章里，不同滞后的矩阵恰好共享一套轴，实际估计出的矩阵通常不能全部变成对角形。若一个方向把两个滞后轮廓不同的源混起来，至少有些滞后的非对角项必须付出代价；如果它们几乎相同，同样大的旋转却可以很便宜。本章先把这个代价写成精确的方差式，再给方向误差界，最后处理两种常被混写的误差：滞后矩估计误差，以及用同一批数据估计白化矩阵造成的误差。

## 残差等于各列混入的轮廓方差

用 $\operatorname{off}(M)$ 表示将矩阵对角位置置零。延用 $C_h=O\operatorname{diag}(\rho_i(h))O^\top$，对正交候选 $U$ 定义
$$
J(U)=\sum_{h\in\mathcal H}\|\operatorname{off}(U^\top C_hU)\|_F^2,\qquad
w_{ij}=(O^\top U)_{ij}^2.
$$
矩阵 $w$ 的各行各列和都为一。列 $j$ 中的 $w_{ij}$ 是候选轴 $j$ 所含第 $i$ 个真实方向的平方投影份额。

**定理 47.1（全局残差恒等式）。** 用 $r_i$ 表示轮廓向量，则
$$
J(U)=\frac12\sum_{j=1}^p\sum_{i,k=1}^p
                 w_{ij}w_{kj}\|r_i-r_k\|^2.
$$
如果 $\delta=\min_{i\ne k}\|r_i-r_k\|>0$（$p\ge2$），就有
$$
\sum_{j=1}^p\big(1-\max_i w_{ij}\big)\le\frac{2J(U)}{\delta^2}.
$$

**证明。** 对每个 $h$，正交变换保持 Frobenius 范数平方 $\sum_i\rho_i(h)^2$，而变换后的第 $j$ 个对角项是 $\sum_i w_{ij}\rho_i(h)$。扣去各对角项的平方，并利用 $w$ 的行和为一，得到
$$
J(U)=\sum_j\left[\sum_i w_{ij}\|r_i\|^2-
                        \left\|\sum_i w_{ij}r_i\right\|^2\right].
$$
展开距离平方给第一式。对非等指标的距离平方用 $\delta^2$ 界住，得 $J(U)\ge\frac{\delta^2}{2}\sum_j(1-\sum_i w_{ij}^2)$。最后 $\sum_i w_{ij}^2\le\max_i w_{ij}$，即得所求。该式并非只描述靠近真轴的局部性质。

## 从带误差的矩阵匹配轴

令 $\widehat C_h=C_h+E_h$ 为对称样本矩，$\varepsilon=(\sum_h\|E_h\|_F^2)^{1/2}$。用帽号表示对应的 $\widehat J$。允许求解器只保证根残差达到全局最小值加 $\eta\ge0$，即 $\sqrt{\widehat J(\widehat U)}\le\inf_U\sqrt{\widehat J(U)}+\eta$。确切全局极小值存在，因为正交群紧且残差连续。

**推论 47.2（可匹配误差界）。** 令 $d=2\varepsilon+\eta$，则 $J(\widehat U)\le d^2$。如果 $d<\delta/2$，存在一个有符号置换矩阵 $P$，使匹配后的锐角 $\theta_j$ 满足
$$
\sum_{j=1}^p\sin^2\theta_j\le\frac{2d^2}{\delta^2},
\qquad
\|\widehat U-OP\|_F\le\frac{2d}{\delta}.
$$

**证明。** 对角清零是范数压缩，矩阵组的平方和范数也满足三角不等式；故任意 $U$ 都有 $|\sqrt{\widehat J(U)}-\sqrt{J(U)}|\le\varepsilon$。在 $O$ 处 $J(O)=0$，所以 $\sqrt{J(\widehat U)}\le\sqrt{\widehat J(O)}+\eta+\varepsilon\le d$。由定理 47.1，所有列各自的最大平方投影都严格超过 $1/2$。两个列的最大值不可能来自同一行，该行之和才是一；因此最大值唯一对应一个排列。取相应符号使内积非负，则 $\sin^2\theta_j=1-\max_i w_{ij}$，第一界即得。最后 $2(1-\cos\theta_j)\le2\sin^2\theta_j$，逐列求和得到 Frobenius 界。

例如两个轮廓相同的源在它们的平面内旋转，完全不抬高残差；如果不同但间距很小，界也会随 $\delta$ 变差。小残差本身不能宣称源已分开，也不证明某个求解器达到了全局最小。计算者若只得到局部解，另需最优性证据或使用一个能验证的残差上界。

## 样本白化：先对齐坐标，再估矩阵误差

给定原空间的估计 $\widehat\Sigma,\widehat\Gamma_h$，其中滞后矩已对称化。为了分析而不是为了计算，先在真实白化坐标里记
$$
D=W\widehat\Sigma W,\quad
F_h=W(\widehat\Gamma_h-\Gamma_h)W,\quad
r=\|D-I\|_F,\quad v=\left(\sum_h\|F_h\|_F^2\right)^{1/2}.
$$
这里 $r$ 是标量矩误差，与前面带下标的轮廓 $r_i$ 不同，令 $m$ 为滞后数。实际采用 $\widehat W=\widehat\Sigma^{-1/2}$，并将矩阵 $\widehat W\widehat\Gamma_h\widehat W$ 交给联合对角化。

**定理 47.3（白化与解混的合成界）。** 若 $r\le1/2$，则 $\widehat\Sigma$ 正定。令 $\varepsilon_* =2v+4\sqrt m\,r$。若 $2\varepsilon_*+\eta<\delta/2$，样本解混矩阵满足
$$
\min_{P\,\text{有符号置换}}\|\widehat U^\top \widehat W A-P^\top\|_F
        \le \frac{2(2\varepsilon_*+\eta)}{\delta}+\sqrt2\,r.
$$

**证明。** $D$ 的谱在 $[1/2,3/2]$。令 $B=D^{-1/2}$，则 $\|B\|_{\rm op}\le\sqrt2$，且由标量中值定理逐特征值应用，$\|B-I\|_F\le\sqrt2\,r$。矩阵 $BW$ 与 $\widehat W$ 都把 $\widehat\Sigma$ 白为 $I$，所以两者仅差左边一个正交变换 $R$：$\widehat W=RBW$。因此实际估计矩阵在回旋后的坐标里为 $B(C_h+F_h)B$。用
$$
B C_h B-C_h=(B-I)C_h B+C_h(B-I)
$$
和 $\|C_h\|_{\rm op}\le1$，可得
$$
\|B(C_h+F_h)B-C_h\|_F
 \le2\|F_h\|_F+(\sqrt2+1)\sqrt2\,r
 \le2\|F_h\|_F+4r.
$$
将各滞后误差的平方和开方，用三角不等式得至多 $\varepsilon_*$。输入矩阵和候选轴一起正交共轭，求解器根残差和容差不变；故对 $R^\top\widehat U$ 使用推论 47.2。最后
$$
\widehat U^\top\widehat W A
   =(R^\top\widehat U)^\top B O;
$$
以 $B=I+(B-I)$ 展开，第一项距某个 $P^\top$ 至多推论的匹配界，第二项的范数正好 $\|B-I\|_F$。相加得结论。

**例 47.1（同一批样本能否既白化又估滞后）。** 假设有 $n$ 个相互独立、同分布的时间块，每块包含零时刻和所有所选滞后处的测量，块内允许相依。已知中心为零。用各块的 $X_0X_0^\top$ 平均估 $\Sigma$，用 $\tfrac12(X_h X_0^\top+X_0 X_h^\top)$ 平均估 $\Gamma_h$。若标准化后 $M=\mathbb E\|WX_0\|^4<\infty$，由独立块的矩阵均值方差计算，
$$
\mathbb E[r^2]\le M/n,\qquad
\mathbb E[v^2]\le mM/n.
$$
理由是中心化不增加均方范数，零时刻外积的 Frobenius 范数平方为 $\|WX_0\|^4$，每个滞后外积的平方期望由 Cauchy–Schwarz 和平稳性界在 $M$ 以下；对称化还是范数压缩。给定阈值 $r_0,v_0>0$，违反 $r\le r_0,v\le v_0$ 的概率至多 $M/(nr_0^2)+mM/(nv_0^2)$。二者可来自同一批块，联合失败率的并集界不要求二者独立。仅有一条长时间序列时，重叠片段不能当作独立块，需要另控其依赖。观测混合退化、含噪或维数随样本增长时，也不能无条件沿用这个界。

## 习题

<div data-mb-exercise="ch47-ex01">

在二维源的平面内用角 $\theta$ 旋转候选轴，证明 $J(U)=\frac12\|r_1-r_2\|^2\sin^2(2\theta)$。当两个轮廓为 $(1/2,1/4)$、$(0,1/4)$，且 $\theta=\pi/8$ 时算出残差。

</div>

<div data-mb-exercise="ch47-ex02">

设 $\delta=0.4,\varepsilon=0.02$，求解器根残差比最小值至多大 $\eta=0.01$。验证匹配条件并求角平方和与 Frobenius 误差上界。

</div>

<div data-mb-exercise="ch47-ex03">

真实白化坐标中有 $C_h=\operatorname{diag}(1/2,1/4)$，估计协方差标准化后为 $D=\operatorname{diag}(121/100,81/100)$，且 $F_h=0$。求重新白化后的滞后矩。方向未变是否意味着分离出的源没有尺度误差？

</div>

<div data-mb-exercise="ch47-ex04">

独立块情形下设 $M=10,n=10^7,m=2,\delta=1/2,\eta=0$，选 $r_0=0.01,v_0=0.02$。计算概率下界并检查是否满足可匹配条件，给一个算出的解混误差界。

</div>

<div data-mb-exercise="ch47-ex05">

设总体 $C_i,C_j$ 对易且算子范数都不超过一，两个样本矩的 Frobenius 误差不超过 $e_i,e_j$。证明样本交换子的 Frobenius 范数不超过 $2(e_i+e_j)+2e_ie_j$。有必要假定两个误差独立吗？

</div>
