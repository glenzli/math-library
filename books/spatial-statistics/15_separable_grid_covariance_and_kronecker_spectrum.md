# 第十五章　一整张网格的协方差，为什么可以拆成两张小表

规则地图上的每两个测点似乎都需要填一个协方差。网格每边各有一千格时，直接写下完整协方差矩阵几乎无法操作；但如果横向与纵向的相似度相乘就给出整体相似度，那么信息其实只写在两张小表里。真正重要的区别是：能用小表记下协方差，还不一定能用小表解决似然与预测。本章给出按列整理观测的准确公式，说明加上同样大小的测量噪声后怎样保住谱分解，并用它算出一个克里金预测及其不确定性。

## 15.1 行与列的两个协方差因子

取完整的 $m\times n$ 网格，记零均值观测矩阵为 $Y$，且
$$
\operatorname{Cov}(Y_{ij},Y_{k\ell})=A_{ik}B_{j\ell}+\sigma^2\mathbf1_{\{i=k,\ j=\ell\}},
\qquad \sigma^2>0.
$$
这里 $A$、$B$ 是实对称半正定矩阵，分别描述两条设计轴上的相关；共同噪声方差 $\sigma^2$ 是加在每个观测上而不是乘进两个轴因子。将 $Y$ 的列自左向右叠成向量 $y=\operatorname{vec}(Y)$，协方差是
$$
K=B\otimes A+\sigma^2 I_{mn}.
$$
乘积中的顺序来自索引而非习惯：$((j-1)m+i,(\ell-1)m+k)$ 位置的乘积项为 $B_{j\ell}A_{ik}$。这个写法不会要求 $A,B$ 可逆，$\sigma^2>0$ 已经让 $K$ 正定。若噪声不是同方差的独立误差，直接套用下面的共同特征向量一般不成立。

可分离是一项模型约束，不是所有规则网格上的真实协方差都会自动分解。它也带来尺度不唯一性：对任意 $c>0$ 将 $A$ 乘 $c$ 并将 $B$ 除 $c$，观测分布不变。若要单独解释各因子大小，需要事先固定某个尺度，例如将一个非零因子的迹归一。

## 15.2 不显式建大矩阵，直接算线性解和似然

**命题 15.1（完整乘积网格的谱计算）。** 写 $A=U\operatorname{diag}(\alpha_i)U^\top$、$B=V\operatorname{diag}(\beta_j)V^\top$，其中 $U,V$ 正交。令 $\widetilde Y=U^\top YV$、$\lambda_{ij}=\alpha_i\beta_j+\sigma^2$。那么
$$
\begin{aligned}
K^{-1}y&=\operatorname{vec}(U T V^\top),\qquad T_{ij}=\widetilde Y_{ij}/\lambda_{ij},\\
\log\det K&=\sum_{i,j}\log\lambda_{ij},\\
y^\top K^{-1}y&=\sum_{i,j}\widetilde Y_{ij}^2/\lambda_{ij}.
\end{aligned}
$$

**证明。** 按列向量化给 $\operatorname{vec}(AZB^\top)=(B\otimes A)\operatorname{vec}(Z)$；逐项展开第 $ij$ 个位置即可验证。于是若 $u_i,v_j$ 是两个因子的单位特征向量，则 $\operatorname{vec}(u_iv_j^\top)=v_j\otimes u_i$ 是大矩阵的单位特征向量，对应特征值 $\lambda_{ij}$。这些外积正交且共有 $mn$ 个，所以给一个完整基。向量在该基的系数按矩阵排成 $U^\top YV$，求逆就是逐项除以正特征值，最后变回原基；行列式和二次型也在该基逐项计算。 $\square$

如果 $Y$ 联合高斯且均值已去除，负对数似然为 $\tfrac12(mn\log(2\pi)+\log\det K+y^\top K^{-1}y)$。命题 15.1 给三项中的两个主计算，但并不改变所使用的似然。对稠密的小因子，特征分解分别用 $O(m^3+n^3)$ 运算，矩阵左右变换用 $O(m^2n+mn^2)$，不必保存 $(mn)^2$ 个相关条目。乘积核上的具体大规模计算可参见 [Saatçi 的论文](https://mlg.eng.cam.ac.uk/pub/pdf/Saa11.pdf)。

## 15.3 两次一维旋转，把预测方差也读出来

设目标为零均值潜在变量 $Z_0$，方差 $s_0^2$ 已知，与全部观测的协方差向量为 $c=b_0\otimes a_0$。该形式来自同一个可分离协方差模型；任意选取 $a_0,b_0,s_0^2$ 之前，须另保证联合协方差半正定。按[第四章](04_areal_gaussian_linear_prediction.md)，最佳线性预测为 $c^\top K^{-1}y$，均方误差为 $s_0^2-c^\top K^{-1}c$；联合高斯时它们也是条件均值和条件方差。

**推论 15.2（乘积网格的预测公式）。** 令 $\widetilde a=U^\top a_0,\widetilde b=V^\top b_0$。则预测及其方差为
$$
\widehat Z_0=\sum_{i,j}\frac{\widetilde a_i\widetilde b_j\widetilde Y_{ij}}{\lambda_{ij}},\qquad
v_0=s_0^2-\sum_{i,j}\frac{(\widetilde a_i\widetilde b_j)^2}{\lambda_{ij}} .
$$

**证明。** 将 $c=\operatorname{vec}(a_0b_0^\top)$ 变到命题 15.1 的外积特征基，其 $ij$ 系数为 $\widetilde a_i\widetilde b_j$。把公式中的内积分别在此基展开，就得到两个式子。 $\square$

这里预测的是潜在值。若要预测目标位置另一次带独立噪声的读数，协方差向量 $c$ 不变，但目标方差需要加那次噪声的方差。除非没有噪声，重访已观察位置也不能把两种目标混为一谈。下一章让一部分格点缺测，此时整格谱仍有用，但不能直接取它的一个子表当作新逆矩阵。

## 习题

[查看本章题解](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$、$B=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}$、$\sigma^2=1$。求 $K$ 的四个特征值和行列式；指出哪个方向的方差最大。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 令 $A=\begin{pmatrix}2&1\\1&3\end{pmatrix}$、$B=\operatorname{diag}(1,2)$、$Y=\begin{pmatrix}1&2\\3&4\end{pmatrix}$。用按列向量化的规则核对 $(B\otimes A)\operatorname{vec}(Y)$。同时说明若把乘积位置交换但仍按列展开，哪里会不同。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 设无测量噪声且两个轴因子正定。目标就是一个实际观察到的潜在格点值。说明预测为什么返回原读数、方差为零；再说明加回训练噪声后为何不能照搬这个结论。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 若无噪声，证明 $\det(B\otimes A)=\det(B)^m\det(A)^n$。当 $\sigma^2>0$ 时应改用什么公式？缩放 $A\mapsto cA,\ B\mapsto B/c$ 是否仍保持全部特征值？

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 沿用练习 15.1 的带噪声协方差。取 $a_0=b_0=(1,1)^\top$、$s_0^2=2$，且 $Y=\begin{pmatrix}1&2\\3&4\end{pmatrix}$。算目标的预测和预测方差，识别实际用到哪一个外积方向。

</div>
