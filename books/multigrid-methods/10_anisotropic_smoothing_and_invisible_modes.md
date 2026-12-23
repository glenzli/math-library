# 第十章　粗网格看不到、逐点平滑又不动的误差

在细网格上，一幅误差图可能沿横向变化很慢、沿纵向每隔一格就改变。若算子在横向的耦合强，在纵向的耦合很弱，这种看起来锯齿很多的误差，残差却不一定大。逐点 Jacobi 主要压下的是相对对角系数而言残差大的模态，不是肉眼看到的所有振荡。若粗网格也正好错过这些纵向锯齿，前后两道处理就都失灵。下面在矩形零边界上把这个现象算到一个精确特征值。

## 10.1 二维的频率，要分成两个方向读

记 $T_n=\operatorname{tridiag}(-1,2,-1)$ 为一维差分矩阵，边界取零，步长和方向常数已吸收到系数里。令横、纵内点数 $n_x=2m_x-1$、$n_y=2m_y-1$，其中 $m_x,m_y\ge2$，取
$$
A=T_{n_x}\otimes I_{n_y}+\varepsilon I_{n_x}\otimes T_{n_y},\qquad 0<\varepsilon\le1. \tag{10.1}
$$
这里 $(B\otimes C)(u\otimes w)=Bu\otimes Cw$，横向较强，纵向系数为 $\varepsilon$。在有 $n$ 个内点的方向上，令
$$
u_{n,k}(i)=\sin\frac{k\pi i}{n+1},\qquad
\lambda_{n,k}=4\sin^2\frac{k\pi}{2(n+1)},\quad 1\le k,i\le n.
$$
按第二章的一维正弦对角化，$T_n u_{n,k}=\lambda_{n,k}u_{n,k}$。故 $u_{n_x,k}\otimes u_{n_y,j}$ 是 $A$ 的特征向量，特征值为 $\lambda_{n_x,k}+\varepsilon\lambda_{n_y,j}$；这些积向量组成一组正交基。这尤其给出 $A$ 正定。

逐点加权 Jacobi 的误差算子是 $S_{\rm pt}=I-\omega A/[2(1+\varepsilon)]$，因为 $A$ 的所有对角元都是 $2(1+\varepsilon)$。在上述模态上乘子为
$$
1-\omega\frac{\lambda_{n_x,k}+\varepsilon\lambda_{n_y,j}}{2(1+\varepsilon)}. \tag{10.2}
$$
$0<\omega\le1$ 时其绝对值小于一，但这不是独立于网格和系数的统一收缩估计。

## 10.2 一个精确地绕过粗网格的波纹

令 $P_x,P_y$ 按第二章作一维线性插值：原粗值放到偶数内点，奇数处取相邻偶点平均，端点补零。若同时在两方向隔点粗化，延拓 $P=P_x\otimes P_y$。粗矩阵取 Galerkin 形式 $A_{\mathrm c}=P^{\mathsf T}AP$，精确粗校正的误差算子 $C=I-PA_{\mathrm c}^{-1}P^{\mathsf T}A$。

**定理 10.1（全粗化与逐点松弛的共同盲点）。** 取
$$
v=u_{n_x,1}\otimes u_{n_y,m_y}.
$$
有 $Cv=v$。若粗校正前后共用固定的 $r\ge1$ 次权重 $\omega$ 的逐点 Jacobi，则两网格误差算子在 $v$ 上的特征值精确等于
$$
\left[1-\omega\frac{\lambda_{n_x,1}+2\varepsilon}{2(1+\varepsilon)}\right]^r. \tag{10.3}
$$
当 $m_x\to\infty$、$\varepsilon\to0$ 时，这个特征值趋于一，因此不存在与 $n_x,\varepsilon$ 无关且严格小于一的统一两网格能量范数界。

**证明。** 纵向模态的相位 $m_y\pi/(n_y+1)=\pi/2$，在偶数点为零，在奇数点交替为 $1,-1$。转置限制在每个粗内点读取偶点加左右奇点各半，故 $P_y^{\mathsf T}u_{n_y,m_y}=0$。于是 $P^{\mathsf T}v=(P_x^{\mathsf T}u_{n_x,1})\otimes(P_y^{\mathsf T}u_{n_y,m_y})=0$。因为 $Av=(\lambda_{n_x,1}+2\varepsilon)v$，粗残差也为零，$Cv=v$。每次逐点平滑只把 $v$ 乘上（10.2），固定的前后步数加成 $r$，所以得到（10.3）。最后 $\lambda_{n_x,1}\to0$，故乘子趋于一。算子范数至少是这个非零特征向量上的范数之比，得到结论。

这个障碍即使精确解粗方程也存在；更勤快地解粗方程处理不了一个始终为零的粗残差。相反，如果只在横向隔点、保留所有纵向点，那么横向的 $P_x^{\mathsf T}u_{n_x,1}\ne0$，所以这道障碍不再成立。能看到这一个模态，并不等于已证明整个半粗化算法收敛；下一章处理后一件事。

## 10.3 也可以改松弛：整条强方向一起动

保持细网格模型（10.1）。把每个固定纵坐标的一整条横行当作一块。于是块对角矩阵为
$$
D_{\rm row}=(T_{n_x}+2\varepsilon I_{n_x})\otimes I_{n_y},\qquad
S_{\rm row}=I-\omega D_{\rm row}^{-1}A .
$$
实际更新是对每一行解一个三对角系统，不必形成 $D_{\rm row}^{-1}$。这些块可分别求解；它们都保留了横向最强的一维耦合。

**命题 10.2（横行 Jacobi 对高频的界）。** 取 $\omega=2/3$。在纵向 $\lambda_{n_y,j}\ge2$ 的积模态上，$S_{\rm row}$ 的乘子绝对值至多 $1/3$。在横向或纵向至少一项特征值达到 $2$ 的全部积模态上，绝对值至多 $2/3$。

**证明。** 在积基中，$D_{\rm row}$ 和 $A$ 同时对角化，$D_{\rm row}^{-1}A$ 的模态特征值为
$$
t_{k,j}=\frac{\lambda_{n_x,k}+\varepsilon\lambda_{n_y,j}}
                  {\lambda_{n_x,k}+2\varepsilon}.
$$
若纵向特征值至少是 $2$，则 $1\le t_{k,j}\le2$，故 $|1-2t_{k,j}/3|\le1/3$。若横向特征值至少是 $2$，利用 $\varepsilon\le1$ 得 $t_{k,j}\ge\lambda_{n_x,k}/(\lambda_{n_x,k}+2\varepsilon)\ge1/2$，而 $t_{k,j}\le2$ 仍成立，故绝对值至多 $2/3$。这些模态也在 $A$ 能量内积中正交，因此同样的因子控制它们所张成子空间的能量范数。

**例题 10.3（同一道波纹，换松弛后的去处）。** 定理 10.1 的纵向特征值恰是 $2$，所以整行松弛在 $v$ 上精确乘 $1-\omega=1/3$。若仍保留全粗化且前后各做一次这种松弛，粗校正依旧不动 $v$，但该模态全过程乘 $1/9$，不再趋于一。此计算只涉及该模态，不把它当作全粗化多层周期的证明。

更一般的各向异性问题可能需要根据强耦合的方向选线或平面，不是沿任一坐标都一样。行松弛与半粗化结合的多层理论可参阅[各向异性模型的 V 循环分析](https://doi.org/10.1137/S0036142996310848)；本章的结论只依赖这里明确列出的常系数矩形和积模态。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 取 $n_x=n_y=3$、$\varepsilon=1/8$、$\omega=2/3$。求定理 10.1 的模态在前后各一次逐点 Jacobi 的两网格中精确乘多少，并与改用整行松弛后的值比较。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 在纵向高频的谱区间 $1\le t\le2$ 上，求使 $\max_{1\le t\le2}|1-\omega t|$ 最小的 $0<\omega\le1$。这个计算是否同时证明两网格算法的最优 $\omega$？

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 分别求 $P_x^{\mathsf T}T_{n_x}P_x$ 和 $M_x=P_x^{\mathsf T}P_x$ 的三对角模板，纵向同理。用这两个模板写出全粗化的 $A_{\mathrm c}$，并在两个方向都有相邻粗内点时算出一条粗格斜对角的系数。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 固定 $0<\omega\le1$，令 $m_x=m\to\infty$、$\varepsilon=m^{-2}$，并保持 $m_y\ge2$。若只对定理 10.1 的模态反复作逐点 Jacobi，将它的能量范数降为初始值的一半，最少步数与 $m$ 是什么量级？

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 精确计算 $P_x^{\mathsf T}u_{n_x,k}$ 在第 $i$ 个粗内点上的值。由此证明取半粗化 $P=P_x\otimes I_{n_y}$ 后，定理 10.1 的模态不再有零粗残差，但模态 $u_{n_x,m_x}\otimes u_{n_y,1}$ 仍有零粗残差，并解释这后一情况为什么不造成同一个失效机制。

</div>
