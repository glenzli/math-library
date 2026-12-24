# 第二十九章　散乱点不必全部精确穿过时，平滑强度怎样只压缩非仿射方向

上一章的二维薄板插值给一组精确数据构造最小弯曲能量的全空间曲面。然而若采样值含有误差，严格穿过每个点可能使曲面承担不必要的局部弯曲。与一维平滑样条一样，可以在数据残差平方和与总弯曲能量之间建立一个可调的比例。由于薄板能量有三维仿射零空间，平滑过程不应把整张曲面的平移和一般斜率也压向零。本章从有限系统的能量配对证明整个全空间变分问题的唯一解，进一步从核矩阵的受限谱读出各方向的收缩、有效自由度及留一个观测点的预测误差。

## 29.1 将数据惩罚与弯曲能量组合

沿用第二十八章的空间 $\mathcal H$、核矩阵 $K$、位置矩阵 $P$，假设 $N$ 个节点互异且 $\operatorname{rank}P=3$。给定数据向量 $y$ 与平滑参数 $\lambda>0$，考虑
$$
 J_\lambda(u)=\sum_{i=1}^N(u(x_i)-y_i)^2+\lambda E(u),
 \qquad u\in\mathcal H.
$$
这里数据误差用平方和而非平均，若改为按 $1/N$ 归一化的目标，平滑参数需作相应变换。

**定理 29.1（薄板平滑样条有限系统）。** 下列系统有唯一解：
$$
 \begin{pmatrix}K+\lambda I&P\\P^{\mathsf T}&0\end{pmatrix}
 \begin{pmatrix}c\\d\end{pmatrix}
 =\begin{pmatrix}y\\0\end{pmatrix}.
$$
令
$$
 u_\lambda(x)=\sum_i c_i\phi(x-x_i)+d_0+d_1x_1+d_2x_2 .
$$
则 $u_\lambda$ 是全空间问题中唯一的最小点，并满足拟合值与残差关系
$$
 \widehat y=(u_\lambda(x_i))_{i=1}^N=Kc+Pd,\qquad
 y-\widehat y=\lambda c .
$$

**证明。** 对齐次有限系统，左乘 $c^{\mathsf T}$ 并用第二行约束，得到
$$
 c^{\mathsf T}Kc+\lambda\|c\|_2^2=0.
$$
由上一章条件正定性，两个加项均非负，且 $\lambda>0$ 迫使 $c=0$，随后 $Pd=0$ 与满列秩给 $d=0$。所以系统可逆。构造的 $u_\lambda$ 由矩约束保证属于 $\mathcal H$，第一行正好给残差关系。

对任意 $w\in\mathcal H$ 展开平方，
$$
 \begin{aligned}
 J_\lambda(u_\lambda+w)-J_\lambda(u_\lambda)
 &=\sum_i w(x_i)^2+\lambda E(w)\\
 &\quad+2\sum_i(\widehat y_i-y_i)w(x_i)
       +2\lambda[u_\lambda,w].
 \end{aligned}
$$
上一章的全空间能量恒等式给 $[u_\lambda,w]=\sum_i c_i w(x_i)$（仿射成分的 Hessian 为零），而 $\widehat y_i-y_i=-\lambda c_i$。故最后两项完全抵消，精确地留下
$$
 J_\lambda(u_\lambda+w)-J_\lambda(u_\lambda)
 =\sum_i w(x_i)^2+\lambda E(w)\ge0.
$$
若等号成立，那么 $E(w)=0$ 使 $w$ 是仿射函数，且其全部节点值为零。由于 $P$ 满列秩，只能 $w=0$。因此这份有限系统的解不仅在有限核表示中最优，而且在整个 $\mathcal H$ 中唯一最优。证毕。

从残差 $y-\widehat y=\lambda c$ 和矩约束 $P^{\mathsf T}c=0$ 可知，残差必与三个仿射数据方向正交。这是保留仿射成分的代数表现。

## 29.2 消去仿射方向并计算平滑谱

记 $L=\operatorname{ran}P\subset\mathbb R^N$，其正交投影及补投影为
$$
 \Pi=P(P^{\mathsf T}P)^{-1}P^{\mathsf T},\qquad Q=I-\Pi .
$$
补空间 $V=L^\perp=\ker P^{\mathsf T}$ 正是条件正定核的作用空间。若在整个数据空间直接将 $K$ 视为正定，就可能错误地处理仿射分量；正确做法是只在 $V$ 上应用受限算子
$$
 K_V=\left.QKQ\right|_V:V\to V.
$$

**命题 29.2（非仿射有效系统）。** 算子 $K_V$ 在 $V$ 上自伴严格正定，有限系统的系数及拟合向量为
$$
 c=(K_V+\lambda I_V)^{-1}Qy,\qquad
 \widehat y=y-\lambda c .
$$
如果 $V=\{0\}$，以上解释成 $c=0$。

**证明。** 对 $c\in V$，有 $Qc=c$，故
$$
 c^{\mathsf T}K_Vc=c^{\mathsf T}Kc .
$$
由推论 28.4 对非零 $c\in V$ 严格为正；对称性来自 $K,Q$ 自伴。有限系统第一行左乘 $Q$，且 $QP=0$、$c\in V$，于是
$$
 (K_V+\lambda I_V)c=Qy .
$$
正定性给唯一解，拟合式由定理 29.1 得到。若 $V=\{0\}$，矩约束直接强迫 $c=0$。证毕。

定义线性平滑矩阵 $H_\lambda$，令 $H_\lambda y=\widehat y$。对 $V$ 取标准正交本征向量 $q_j$ 及相应正本征值 $\mu_j$（$1\le j\le N-3$）。

**定理 29.3（平滑谱及仿射再现）。** 平滑矩阵在全数据空间的谱分解为
$$
 H_\lambda=\Pi+
 \sum_{j=1}^{N-3}\frac{\mu_j}{\mu_j+\lambda}\,q_jq_j^{\mathsf T}.
$$
所以它自伴、正半定且范数为一，在三维仿射数据子空间上恰为恒等，在非仿射方向上的收缩因子严格介于零和一之间。特别地，定义有效自由度为 $\operatorname{tr}H_\lambda$，则
$$
 \operatorname{tr}H_\lambda
 =3+\sum_{j=1}^{N-3}\frac{\mu_j}{\mu_j+\lambda}.
$$
当 $\lambda\downarrow0$ 时 $H_\lambda\to I$、迹趋于 $N$；当 $\lambda\to\infty$ 时 $H_\lambda\to\Pi$、迹趋于三。

**证明。** 由命题 29.2，
$$
 H_\lambda=I-\lambda(K_V+\lambda I_V)^{-1}Q.
$$
对 $L$ 内的向量，$Q$ 为零，故该方向的作用是恒等。对 $V$ 的第 $j$ 个本征向量，作用因子为 $1-\lambda/(\mu_j+\lambda)=\mu_j/(\mu_j+\lambda)$。将这组正交方向合起来便得谱表示及迹公式。各谱因子都在 $[0,1]$ 中，附加三份恒等方向故范数为一；$\mu_j>0$ 使非仿射方向的两个极限显然成立。因空间有限维，逐个因子的极限也给出算子范数极限。证毕。

若数据精确来自仿射函数，$y\in L$，则 $c=0$、拟合数据和原数据相同；由于仿射函数唯一对应于这些数据节点的值，得到的平滑曲面正是原仿射曲面。这对任何 $\lambda$ 都成立，不是只在误差很小或参数趋零时才成立的近似。

## 29.3 两种代价沿平滑参数怎样交换

设数据分解 $y=\Pi y+\sum_j\beta_jq_j$，由上述有效系统得
$$
 c=\sum_j\frac{\beta_j}{\mu_j+\lambda}q_j .
$$
因此数据残差平方和与能量分别为
$$
 \begin{aligned}
 R(\lambda)&=\|y-\widehat y\|_2^2
 =\sum_j\frac{\lambda^2\beta_j^2}{(\mu_j+\lambda)^2},\\
 E(u_\lambda)&=c^{\mathsf T}Kc
 =\sum_j\frac{\mu_j\beta_j^2}{(\mu_j+\lambda)^2}.
 \end{aligned}
$$
第一式用 $y-\widehat y=\lambda c$；第二式用上一章的能量恒等式。对于每个 $\mu_j>0$，函数 $\lambda/(\mu_j+\lambda)$ 随 $\lambda$ 严格增加，而 $1/(\mu_j+\lambda)^2$ 随之严格减少。所以如果有任意非仿射分量 $\beta_j\ne0$，数据误差随参数增加严格增大，弯曲能量严格减小。若 $y$ 全部仿射，二者恒为零。

由此还能得到精确的目标最小值
$$
 \min J_\lambda=R(\lambda)+\lambda E(u_\lambda)
   =\sum_j\frac{\lambda\beta_j^2}{\mu_j+\lambda}.
$$
把这些谱表达分开有助于判断参数的取舍：总目标最小值仍随 $\lambda$ 增大（弯曲被施加更大惩罚），但实际最优曲面的弯曲量下降。不能把最小总目标的增长误读为曲面的弯曲越来越剧烈。

例如在单位正方形的四个顶点 $(0,0),(1,0),(0,1),(1,1)$ 上，取 $v=(1,-1,-1,1)^{\mathsf T}$，定义 $\kappa=\log2/(8\pi)>0$。上一章的练习表明 $V$ 由 $v$ 张成且 $Kv=\kappa v$。因此对交错数据 $y=v$，
$$
 c=\frac{v}{\kappa+\lambda},\qquad
 \widehat y=\frac{\kappa}{\kappa+\lambda}v,\qquad
 E(u_\lambda)=\frac{4\kappa}{(\kappa+\lambda)^2}.
$$
它是仅有一个非仿射方向的平滑例子。将 $\lambda$ 取为 $\kappa$，交错方向的拟合振幅刚好减半，而任意附加的仿射数据分量仍然保持不变。

## 29.4 留一个点的预测误差与杠杆值

考虑删除第 $i$ 个数据后，用相同的 $\lambda$、相同的平方和归一化拟合其余 $N-1$ 个节点。记删除后的唯一平滑样条为 $u_\lambda^{(-i)}$，在被删节点上的预测为
$$
 \widehat y_i^{(-i)}=u_\lambda^{(-i)}(x_i).
$$
假设余下节点仍有三个不共线的位置。这保证删减问题的仿射部分仍被数据唯一确定。令 $H_{\lambda,ii}$ 为原平滑矩阵的第 $i$ 个对角元。

**定理 29.4（精确删除误差）。** 在上述条件下，$H_{\lambda,ii}<1$，并有
$$
 y_i-\widehat y_i^{(-i)}
 =\frac{y_i-\widehat y_i}{1-H_{\lambda,ii}}.
$$
如果每次删除单点后仍满足满秩条件，则留一交叉验证的平均平方误差为
$$
 \mathrm{CV}(\lambda)=\frac1N\sum_{i=1}^N
 \left(\frac{y_i-\widehat y_i}{1-H_{\lambda,ii}}\right)^2.
$$

**证明。** 先证对角元严格小于一。设 $e_i$ 为第 $i$ 个标准坐标向量。由谱表示，
$$
 1-H_{\lambda,ii}
 =\sum_j\frac{\lambda}{\mu_j+\lambda}|q_j^{\mathsf T}e_i|^2.
$$
右边非负且在 $Qe_i\ne0$ 时严格正。若 $Qe_i=0$，则 $e_i\in L$，即存在仿射数据系数 $d$ 满足 $Pd=e_i$。删去第 $i$ 行后，剩下的矩阵记为 $P_{-i}$，则 $P_{-i}d=0$ 而 $d\ne0$，与余下节点满秩矛盾。因此 $H_{\lambda,ii}<1$。

接下来令 $z=\widehat y_i^{(-i)}$，并创建一个修改数据向量 $y'$：除了第 $i$ 个观测被替为 $z$，其它均与 $y$ 相同。由于删减问题的最小点 $u_\lambda^{(-i)}$ 在 $x_i$ 处满足 $u_\lambda^{(-i)}(x_i)=z$，所以将平方惩罚 $(u(x_i)-z)^2$ 加回删减目标不会在该函数上增加任何代价，也不可能使其他函数取得更小的代价。因此它仍是修改后全数据问题的唯一解。

线性平滑公式给其完整拟合向量 $H_\lambda y'$。第 $i$ 项于是满足
$$
 z=(H_\lambda y')_i=\widehat y_i+H_{\lambda,ii}(z-y_i).
$$
整理并利用 $1-H_{\lambda,ii}>0$，即得所需删除误差关系。对于每个满足条件的 $i$ 重复同样计算，求平方平均就得到交叉验证公式。证毕。

这个公式只需原问题的拟合残差和矩阵对角元，不必逐个重新求解 $N$ 个删减系统；但是其成立需要删除后的数据问题仍然唯一可解，并且平方和的平滑参数保持相同。若使用的是每次按新样本数归一化的拟合损失，必须相应处理 $\lambda$ 的缩放，不能直接照搬旧公式。

还可以区分完全留一与谱平均读数。当 $\operatorname{tr} H_\lambda<N$ 时，定义常用的广义交叉验证读数
$$
 \mathrm{GCV}(\lambda)
 =\frac{\|y-\widehat y\|^2/N}
        {(1-\operatorname{tr}H_\lambda/N)^2}.
$$
它将精确留一公式中的每个杠杆值 $H_{\lambda,ii}$ 替换为平均杠杆值，通常是一个近似而非逐点等式；若所有对角元恰好相同，则两者恰相等。当 $N=3$ 且节点不共线时，原拟合空间全是仿射数据、$H_\lambda=I$，删除一个点之后仿射参数不再唯一，平均形式也没有意义。

延伸阅读：P. Craven 与 G. Wahba 的 [Smoothing noisy data with spline functions](https://pages.stat.wisc.edu/~wahba/ftp1/oldie/craven.wah.pdf) 讨论平滑样条的广义交叉验证思想。本章的平滑矩阵和留一公式来自二维薄板能量有限系统的直接推导。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1** 取 29.3 节的单位正方形及数据 $y=v$，令 $\lambda=\kappa$。求 $c,\widehat y$、残差平方和、曲面弯曲能量及最优目标值。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2** 同一单位正方形上求 $\lambda=\kappa$ 和 $\lambda=2\kappa$ 时的有效自由度，说明平滑参数变大时的变化，并给出参数两端的极限。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3** 若全部数据恰是某仿射函数的节点值，验证对于任意 $\lambda>0$，$J_\lambda$ 的最优值为零且唯一最优解是该仿射函数。说明与谱分解的关系。

</div>

<div data-mb-exercise="ch29-ex04">

**29.4** 在单位正方形上取数据 $y=v$，求任意 $\lambda>0$ 时的 $H_{\lambda,ii}$ 和每一个留一预测误差，进一步求留一均方误差。用删除 $(0,0)$ 后三点决定的仿射函数独立核验一个预测值。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5** 对一般满秩节点，若 $Qy\ne0$，利用谱公式证明数据残差平方和关于 $\lambda>0$ 严格增加，而弯曲能量严格减少；若 $Qy=0$ 则结论如何变化？

</div>

[本章习题解答](SOLUTIONS.md#第二十九章)
