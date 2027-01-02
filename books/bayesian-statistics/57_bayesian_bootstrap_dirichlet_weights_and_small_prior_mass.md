# 第五十七章　贝叶斯自助法的 Dirichlet 权重与先验质量极限

普通自助法从观测记录中有放回地抽取一份新表，某条记录可能从未抽到，也可能被复制多次。贝叶斯自助法不抽整数份数，而给所有已见记录一组连续的随机权重。本章从 Dirichlet 过程后验导出这种权重，说明消失的究竟是哪一份先验质量，并把它生成的均值散布和普通自助法直接比较。

## 57.1 已观测质量与剩余先验质量

先验取 $P\sim\mathrm{DP}(\alpha,H)$，浓度 $\alpha>0$，$H$ 是非原子的基概率测度。固定 $n\ge1$ 条观测 $x_1,\ldots,x_n$，归并后得不同位置 $y_1,\ldots,y_m$，其次数为 $n_1,\ldots,n_m$。根据[第十九章](19_dirichlet_process_stick_breaking_and_conjugacy.md)，后验的浓度测度为 $\alpha H+\sum_{j=1}^m n_j\delta_{y_j}$。这里将观测值按实际位置归并；假定 $H$ 在这些固定位置不另加点质量。

**定理 57.1（贝叶斯自助的后验极限）。** 后验随机测度 $P_\alpha$ 可表示为

$$
 P_\alpha=W_0P_0+\sum_{j=1}^{m}W_j\delta_{y_j},\qquad
 (W_0,W_1,\ldots,W_m)\sim\operatorname{Dirichlet}(\alpha,n_1,\ldots,n_m),
 \tag{57.1}
$$

其中 $P_0\sim \mathrm{DP}(\alpha,H)$ 与这些权重独立。定义贝叶斯自助随机测度
$P_{\mathrm{BB}}=\sum_j [W_j/(1-W_0)]\delta_{y_j}$，
其权重向量服从 $\operatorname{Dirichlet}(n_1,\ldots,n_m)$，不依赖 $\alpha$。在上述耦合上，$E\|P_\alpha-P_{\mathrm{BB}}\|_{\mathrm{TV}}=\alpha/(\alpha+n)$，其中总变差取 $\sup_B|P_\alpha(B)-P_{\mathrm{BB}}(B)|$。因此在先固定数据之后，$\alpha\downarrow0$ 得到贝叶斯自助极限。

**证明。** 独立取形状 $\alpha,n_1,\ldots,n_m$、共同速率一的 Gamma 变量 $G_0,G_1,\ldots,G_m$，以其总和归一化为 $W_j$。由于 $P_0$ 对任一有限分割的质量是参数为该分割各处 $\alpha H$ 的 Dirichlet 向量，$G_0P_0$ 在这些块上的质量具有独立 Gamma 律；这是“总 Gamma 量与比例独立”的逆向构造。再把 $G_j$ 质量加到恰好含 $y_j$ 的块上，得到形状按后验浓度测度相加的独立 Gamma，归一化即证明（57.1）的所有有限分割边缘。

去掉 $G_0$ 后重新归一化给后验观测权重 $G_j/\sum_{k\ge1}G_k$，具有所称的 Dirichlet 律。又 $P_\alpha-P_{\mathrm{BB}}=W_0(P_0-P_{\mathrm{BB}})$。$H$ 在有限观测集合上的质量为零，故 $P_0$ 在那里几乎必然也为零；与完全支撑在该集的 $P_{\mathrm{BB}}$ 的总变差为一。因此距离恰为 $W_0$，其期望是 $\alpha/(\alpha+n)$。这个极限只说明给定有限数据后的后验怎样靠近，不是说把 $\alpha=0$ 直接写成一个适当的 Dirichlet 过程先验。

## 57.2 重复观测的 Dirichlet 权重合并

计算时可以对每条记录分别独立抽 $E_i\sim\operatorname{Exp}(1)$，然后取 $V_i=E_i/\sum_k E_k$。这样 $(V_i)$ 为 $\operatorname{Dirichlet}(1,\ldots,1)$，并输出 $\sum_i V_i\delta_{x_i}$。若几个 $x_i$ 恰相同，其指数变量的和是形状为重复次数的 Gamma，合并后正好得到（57.1）的观测部分。重复值没有创造额外的支持点，但其总权重通常增大。

**命题 57.2（线性统计量的精确散布）。** 记 $z_i=f(x_i)$、$\bar z=n^{-1}\sum_i z_i$、$s_n^2=n^{-1}\sum_i(z_i-\bar z)^2$。在固定样本上，$T_{\mathrm{BB}}=\sum_i V_i z_i$ 满足

$$
 E_{\mathrm{BB}}T_{\mathrm{BB}}=\bar z,\qquad
 \operatorname{Var}_{\mathrm{BB}}(T_{\mathrm{BB}})=\frac{s_n^2}{n+1}.
 \tag{57.2}
$$

**证明。** Dirichlet 矩给 $EV_i=1/n$，$EV_iV_j=(1+\mathbf1_{\{i=j\}})/[n(n+1)]$。先把各 $z_i$ 换为中心化值，展平方后利用中心化和为零，得到 $\sum_i(z_i-\bar z)^2/[n(n+1)]$，即（57.2）。

普通自助法是对经验分布独立抽 $n$ 次，再取均值：固定原样本下，其均值同为 $\bar z$，方差为 $s_n^2/n$。两种方差渐近接近，但有限分布不同。例如只有两个不同观测时，普通自助均值取三个离散值，而贝叶斯自助均值在两观测之间均匀。

## 57.3 贝叶斯自助分布的支持

无论如何随机权重，$P_{\mathrm{BB}}$ 都集中在原样本支持上。若某个集合里没有见过点，它的质量在该后验极限里恒为零。这不是用若干次模拟就能填补的缺口：模拟次数更多，只会更精确地看到这个退化分布。小浓度解释因此不适合用来宣称“数据没有给任何例子，所以真实概率恰好为零”；下一章区分可由已见支持解释的均值与这个稀有边界。

## 习题

[查看本章题解](SOLUTIONS.md#第五十七章)

<div data-mb-exercise="ch57-ex01">

**练习 57.1（两条相同记录）。** 数据为 $(0,1,1)$，写出贝叶斯自助给予点一的总权重的分布，以及均值统计量的平均和方差。

</div>

<div data-mb-exercise="ch57-ex02">

**练习 57.2（比较两个固定样本方差）。** 对取值 $(1,2,4)$，分别计算普通自助均值和贝叶斯自助均值的条件方差。两者的条件平均是多少？

</div>

<div data-mb-exercise="ch57-ex03">

**练习 57.3（后验结果恰离观测支持多远）。** 给定 $n$ 条观测且 $H$ 在各观测点无原子，求 $P_\alpha$ 放在观测支持以外的质量分布。为什么它也是与本章耦合的贝叶斯自助随机测度之间的确切总变差？

</div>

<div data-mb-exercise="ch57-ex04">

**练习 57.4（两个不同观测的完整分布）。** 对 $x_1<x_2$，分别写出两种自助均值的分布；算出贝叶斯自助的 $90\%$ 等尾区间。

</div>

<div data-mb-exercise="ch57-ex05">

**练习 57.5（观测外事件与固定正浓度）。** 若某个集合 $A$ 未出现任何观测而 $0<H(A)<1$，求 $P_\alpha(A)$ 的固定浓度后验分布。比较其平均与贝叶斯自助中相同集合的质量。

</div>
