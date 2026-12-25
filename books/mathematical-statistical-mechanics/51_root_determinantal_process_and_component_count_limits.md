# 第五十一章　森林根的位置会互相排斥，根数却能用独立 Bernoulli 谱完整描述

上一章用辅助顶点证明了有根森林配分函数 $\det(L+Q)$，并从其导数得到单个顶点为根的概率。本章对全部根权同时作变化，得出根集合的有限行列式概率律，再在统一根权的模型中求总分量数的精确概率生成函数及均值、方差。最后严格研究小质量的单根生成树极限与大质量的孤立根极限。这是一种将 Gaussian 协方差、组合森林与谱概率统一起来的有限模型。

## 51.1　根集合的多点生成函数

继续使用上一章 $H=L+Q$、$G_Q=H^{-1}$，定义对称矩阵
$$
 K_{\mathcal R}=Q^{1/2}G_Q Q^{1/2}.
 \tag{51.1}
$$
它严格正定且不超过恒等矩阵（以二次型意义）。理由是
$$
 K_{\mathcal R}^{-1}
      =I+Q^{-1/2}LQ^{-1/2}\succeq I.
$$
故其所有特征值在 $(0,1]$。与第四十九章的树边协方差投影不同，这个根集合核通常不是投影，而是一个正定收缩矩阵；对 $n>1$ 的连通图，恰有一个特征值为一。

**定理 51.1（根集包含的行列式公式）。** 记 $I_i=\mathbf1_{\{i\in\mathcal R\}}$。对任意顶点子集 $S$，有
$$
 \mathbb P_Q(S\subset\mathcal R)=\det (K_{\mathcal R})_{SS}.
 \tag{51.2}
$$
对两个不同顶点 $i,j$，
$$
 \operatorname{Cov}(I_i,I_j)=-|(K_{\mathcal R})_{ij}|^2.
 \tag{51.3}
$$

**证明。** 以实参数 $t_i>-1$ 将根权改为 $q_i(1+t_i)$，原来森林的权重乘上 $\prod_i(1+t_i I_i)$。因此从 (50.1) 得
$$
 \begin{aligned}
 \mathbb E_Q\prod_i(1+t_i I_i)
 &=\frac{\det(H+Q^{1/2}D_tQ^{1/2})}{\det H}\\
 &=\det(I+D_tK_{\mathcal R}),
 \end{aligned}
 \tag{51.4}
$$
其中 $D_t=\operatorname{diag}(t_i)$；末式是矩阵行列式乘法及 Sylvester 恒等式。两边均是多变量有限多项式，在开实区域上的相等给多项式恒等。将右侧按行多线性展开，选 $D_tK_{\mathcal R}$ 的 $S$ 行和恒等矩阵的其余行，得到 $\prod_{i\in S}t_i$ 的系数 $\det(K_{\mathcal R})_{SS}$。左侧同一系数为 $\mathbb E\prod_{i\in S}I_i$，故得 (51.2)。两元素的二阶主子式为 $K_{ii}K_{jj}-K_{ij}^2$，减去两边缘概率乘积得 (51.3)。证毕。

这就是确定根集合联合包含概率的有限 determinantal 模型。两点负相关已经由核给出；本章不据此自动声称对任意两个单调集合事件均有负相关，后一性质需要更强的论证。

## 51.2　根数的完整概率生成式

设 $N=|\mathcal R|$，这也是森林分量数。利用 (51.4) 令所有 $t_i=s-1$，得到
$$
 \mathbb E_Q s^N=\det(I+(s-1)K_{\mathcal R})
                   =\prod_{\nu=1}^n(1-\theta_\nu+s\theta_\nu),
 \tag{51.5}
$$
其中 $\theta_\nu$ 为 $K_{\mathcal R}$ 的特征值。多项式右侧各因子正好是 Bernoulli$(\theta_\nu)$ 的概率生成函数。

**定理 51.2（根数的谱 Bernoulli 表示）。** 设 $Y_\nu$ 为独立 Bernoulli 变量，$\mathbb P(Y_\nu=1)=\theta_\nu$。则
$$
 N\overset{\rm law}=\sum_{\nu=1}^nY_\nu,\qquad
 \mathbb E N=\operatorname{tr}K_{\mathcal R},\qquad
 \operatorname{Var}N=\operatorname{tr}(K_{\mathcal R}-K_{\mathcal R}^2).
 \tag{51.6}
$$

**证明。** (51.5) 两边都由有限次数的概率生成多项式确定分布，故与独立 Bernoulli 和的多项式相同便推出分布相同。期望和方差分别等于各独立变量的均值之和及方差之和，即 $\sum\theta_\nu$ 与 $\sum\theta_\nu(1-\theta_\nu)$，由谱分解转为迹表达式。证毕。

重要的是这些独立变量属于抽象谱索引，并不是森林中各顶点的实际根指示变量。后者一般互相负相关。只对总数而言，两种不同的概率构造给同一分布。

在统一根权 $Q=qI$ 的情形，$\theta_\nu=q/(\lambda_\nu+q)$，所以
$$
 \begin{aligned}
 \mathbb E_q N
    &=1+\sum_{\nu=2}^n\frac q{\lambda_\nu+q},\\
 \operatorname{Var}_q N
    &=\sum_{\nu=2}^n\frac{q\lambda_\nu}{(\lambda_\nu+q)^2}.
 \end{aligned}
 \tag{51.7}
$$
零模式的 Bernoulli 变量恒为一，这从谱上编码了“森林至少有一个分量”。

## 51.3　质量参数对分量期望的导数

**推论 51.3（有限模型的涨落响应关系）。** 对 $q>0$，
$$
 \frac{d}{d\log q}\mathbb E_qN=\operatorname{Var}_q N.
 \tag{51.8}
$$
特别地当 $n>1$ 且图连通，根数期望随 $q$ 严格增加。

**证明。** 由 (51.7)，对 $q\,d/dq$ 求导得 $q\lambda_\nu/(\lambda_\nu+q)^2$ 并求和，正是方差。另一证明不依赖谱：每个森林构形权重含 $q^N$，故有限和给 $(q\,d/dq)\log Z=\mathbb E_qN$，再求一次导数时需对分子分母同时求导，得到 $\mathbb E_qN^2-(\mathbb E_qN)^2$。若 $n>1$ 连通，至少 $\lambda_2>0$，其对应方差项在 $q>0$ 时严格正，故单调性严格。证毕。

若比较不同规模的图，$\lambda_\nu$ 尤其小的非零谱会控制很小 $q$ 的新增分量数；不能在没有谱下界时把下面有限固定图的误差估计直接变为一致的无限体积极限。

## 51.4　小质量时恢复生成树，但根的位置仍有随机性

**定理 51.4（固定连通图上的小质量极限）。** 令 $Q=qI$，固定有限连通图，$q\downarrow0$。则
$$
 \mathbb P_q(N=1)=\prod_{\nu=2}^n\frac{\lambda_\nu}{\lambda_\nu+q}
     =1-q\sum_{\nu=2}^n\lambda_\nu^{-1}+O(q^2).
 \tag{51.9}
$$
以及
$$
 \mathbb E_qN=1+q\sum_{\nu=2}^n\lambda_\nu^{-1}+O(q^2),
 \quad
 \operatorname{Var}_qN=q\sum_{\nu=2}^n\lambda_\nu^{-1}+O(q^2).
 \tag{51.10}
$$
条件于 $N=1$ 时，无根边集恰服从加权生成树概率法，唯一根独立地在全部 $n$ 个顶点上均匀选择；因此这一条件分布就是完整随机森林的小质量极限。

**证明。** 零模式贡献一个确定的一，其余 Bernoulli 全为零的概率为 (51.9) 的乘积。固定图上各 $\lambda_\nu>0$（$\nu\ge2$），有限乘积在 $q=0$ 的 Taylor 展开给所列首项；将 $q/(\lambda_\nu+q)$ 与 $q\lambda_\nu/(\lambda_\nu+q)^2$ 分别展开即得 (51.10)。对于只有一棵树的构形，每个根选择权都为相同的 $q$，而边集权重不依赖根，所以条件于 $N=1$，边集按 $\prod_e w_e$ 归一化，根独立均匀。由 $\mathbb P_q(N=1)\to1$ 即得完整有限分布收敛。证毕。

从矩阵核也可看到，$qG_{qI}$ 在常数模式上为恒等、在其它模式上趋于零，故
$$
 K_{\mathcal R}\longrightarrow \frac1n\mathbf1\mathbf1^T.
$$
这个秩一投影产生“恰选一个均匀位置”的根集合，与上述精确组合解释一致。若仅让权重按 $Q=qQ_0$、$Q_0$ 固定正对角变化，单分量条件下的根权不等，极限根选择概率会正比于 $(Q_0)_{ii}$；均匀是统一根权的特例。

## 51.5　大质量时趋向孤立根与少量边

当 $q\to\infty$ 时，各 $\theta_\nu\to1$，因此总根数趋于 $n$，所有点孤立。令 $M=n-N=|F|$ 为森林边数，在固定图上，
$$
 \begin{aligned}
 \mathbb E_q M
   &=\sum_{\nu=2}^n\frac{\lambda_\nu}{q+\lambda_\nu}
     =q^{-1}\operatorname{tr}L+O(q^{-2}),\\
 \operatorname{Var}_q M
   &=q^{-1}\operatorname{tr}L+O(q^{-2}).
 \end{aligned}
 \tag{51.11}
$$
这由 (51.7) 对大 $q$ 逐项展开得到。由于 $\operatorname{tr}L=2\sum_e w_e$，新增一条边的首阶权重含有因子二，这与两顶点组成一个分量时有两种根选择完全吻合。

也可以直接用上一章的边缘公式。对 $q>\|L\|_{\rm op}$，Neumann 级数给
$$
 (L+qI)^{-1}=q^{-1}I-q^{-2}L+O(q^{-3})
$$
（固定有限图的算子范数）。于是每条非自环边的包含概率为
$$
 \mathbb P_q(e\in F)
       =\frac{2w_e}{q}-\frac{w_e b_e^TLb_e}{q^2}+O(q^{-3}),
 \tag{51.12}
$$
因为 $b_e$ 恰有两个非零分量 $\pm1$。对边求和核对首项为 $2\sum_e w_e/q$，与根数谱给出的 (51.11) 一致。这种独立复算显示根权越大，分量通常越小，但此处的精确结论是关于固定图的概率和矩；更大的图还须控制谱分布与尺度。

## 习题

<div data-mb-exercise="ch51-ex01">

**51.1　两顶点的根集核。** 两个顶点以权 $w$ 连边，统一根权为 $q>0$。求 $K_{\mathcal R}$、两个点同时为根的概率和根指示变量的协方差，并与直接枚举一致。

</div>

<div data-mb-exercise="ch51-ex02">

**51.2　完全图的根数谱。** 对 $n$ 个顶点的完全图、每条边权 $w>0$，写出图 Laplace 谱，并利用 (51.5) 求根数 $N$ 的精确分布（可用二项分布表示）及均值。

</div>

<div data-mb-exercise="ch51-ex03">

**51.3　独立谱变量不等于实际变量。** 用练习51.1的结果说明为什么两个根指示不是独立 Bernoulli 变量；而 $N$ 又确实有一个独立 Bernoulli 和的表示。

</div>

<div data-mb-exercise="ch51-ex04">

**51.4　路径三顶点的小质量展开。** 三顶点路径、两边权均为一，求其 Laplace 谱，并计算 (51.9)、(51.10) 中的领先修正系数。

</div>

<div data-mb-exercise="ch51-ex05">

**51.5　大质量的下一项核验。** 对练习51.4的三顶点路径，利用 (51.12) 求每条边出现概率直到 $q^{-2}$ 项，再与谱公式求 $\mathbb E M$ 到同一阶进行核对。

</div>

[查看本章题解](SOLUTIONS.md#第五十一章)
