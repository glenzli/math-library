# 第一百六十四章　Dyson 矩阵布朗运动：从特征值微分到不碰撞

此前各章主要研究随机矩阵在一个固定时刻的谱。若矩阵的每个独立坐标都做布朗运动，特征值是否也只是各自独立的布朗运动？特征值的二阶微分使矩阵噪声在谱坐标中产生排斥漂移，漂移的分母恰是两特征值的间隔。本章从这个可计算的局部变化推导 Dyson 方程，然后证明奇异排斥不会引发有限时间碰撞或逃向无穷。

## 164.1　简单谱处的二阶特征值微分

设 $A$ 是实对称或复 Hermitian 矩阵，特征值互异，记 $\lambda_1<\cdots<\lambda_n$ 及规范正交特征向量 $u_i$。设 $E$ 为同类型确定性的矩阵。在充分小实参数 $s$ 下，$A+sE$ 的特征值保持简单，可以在 $0$ 附近选取光滑的特征值及特征向量分支（例如简单谱特征投影随参数光滑，再作用在原特征向量上并规范化）。

**引理 164.1（特征值二阶变分）。** 在 $s=0$ 处，
$$
\lambda_i'(0)=u_i^*Eu_i,\qquad
\lambda_i''(0)=2\sum_{j\ne i}\frac{|u_j^*Eu_i|^2}{\lambda_i-\lambda_j}.
\tag{164.1}
$$

**证明。** 对 $(A+sE)u_i(s)=\lambda_i(s)u_i(s)$ 微分，左乘 $u_i^*$，因 $u_i^*A=\lambda_i u_i^*$，得到一阶式。左乘 $u_j^*$（$j\ne i$），则给 $u_j^*u'_i=(u_j^*Eu_i)/(\lambda_i-\lambda_j)$。再对 $\lambda_i'(s)=u_i(s)^*Eu_i(s)$ 微分，得 $\lambda_i''(0)=2\operatorname{Re}((u'_i)^*Eu_i)$。将 $u'_i$ 在基 $u_j$ 中展开。沿 $u_i$ 的系数实部为零（由单位长度微分），而 $u_i^*Eu_i$ 实数，故这项对实部无贡献。其他各项代入上面的投影表达式，即得二阶公式。证毕。

当 $E$ 与 $A$ 可交换且谱简单时，该共同特征基中 $E$ 对角，所有二阶项为零。随机矩阵噪声一般不具此性质，正是非对角噪声引发谱坐标的二阶漂移。

## 164.2　两种矩阵噪声及其谱方程

复 Hermitian 布朗运动 $W(t)$ 取以下独立实标准布朗坐标：$W_{ii}=B_{ii}$，对 $i<j$ 有 $W_{ij}=(B_{ij}+iC_{ij})/\sqrt2$、$W_{ji}=\overline{W_{ij}}$。这正是在 Hermitian 实向量空间的迹内积 $\langle A,E\rangle=\operatorname{Tr}(AE)$ 下取标准各向同性布朗运动。实对称版本取 $W_{ii}=\sqrt2 B_{ii}$、$W_{ij}=W_{ji}=B_{ij}$（$i<j$），在实对称迹内积下它等于各向同性布朗运动的 $\sqrt2$ 倍。两者的增量协方差分别在酉共轭和正交共轭下保持不变。

**定理 164.2（Dyson 方程的矩阵来源）。** 令 $A(t)=A_0+W(t)$，$A_0$ 有简单谱。在保持简单谱的随机开区间中，升序特征值满足
$$
d\lambda_i=\sqrt{2/\beta}\,dB_i+
 \sum_{j\ne i}\frac{dt}{\lambda_i-\lambda_j},\qquad
\beta=\begin{cases}1&\text{实对称},\\2&\text{复 Hermitian},\end{cases}
\tag{164.2}
$$
其中 $B_i$ 是相互独立的标准布朗运动（到所述区间停止）。

**证明。** 当谱简单时，各 $\lambda_i$ 是矩阵坐标的光滑函数。对独立布朗坐标应用 Itô 公式，使用引理 164.1 的一阶项和二阶项。任意时刻在当前特征基中，矩阵噪声依旧有相同的瞬时协方差：因为共轭作用在线性坐标中是固定的正交变换，适应的特征基也保持随机积分的相应瞬时二次协变差。可用局部光滑特征投影并把特征基在随机区间拼接为可预测选择；计算并不依赖特征向量的符号或相位。一阶鞅分量 $dN_i=u_i^*dW u_i$ 满足 $d\langle N_i,N_j\rangle=(2/\beta)\mathbf1_{i=j}dt$。归一后的向量连续鞅在碰撞前具有单位协变差，由 Lévy 布朗运动刻画（在停止点后可补独立布朗增量）即得到所述布朗项。二阶漂移由 Itô 的 $1/2$ 与 (164.1) 的因子 2 消去，在每个 $j\ne i$ 上，噪声矩元的模平方二次变差率都是 1，故留下 $dt/(\lambda_i-\lambda_j)$。证毕。

由于 $\lambda_i-\lambda_j<0$ 表示当前点在另一点左侧，这一漂移向左推动较左的点，向右推动较右的点。漂移不是外加的物理力，而是从矩阵空间换到谱坐标后自然出现的二阶补偿。

## 164.3　平方半径与对数 Vandermonde

现在独立考虑 (164.2) 的任意实参数 $\beta\ge1$，在开序室 $\mathcal C_n=\{\lambda_1<\cdots<\lambda_n\}$ 内从确定性初值出发。漂移在此开集内局部 Lipschitz，所以存在唯一强解直至离开任意有界且间隔有正下界的紧区域。本节建立两条用于延拓的恒等式。

记 $S=\sum_i\lambda_i^2$。由 Itô 公式及成对分母相消，
$$
dS=2\sqrt{2/\beta}\sum_i\lambda_i\,dB_i+
 (2n/\beta+n(n-1))dt .
\tag{164.3}
$$
其中每个无序对 $i<j$ 的两项 $\lambda_i/(\lambda_i-\lambda_j)+\lambda_j/(\lambda_j-\lambda_i)=1$。这比逐项估计奇异漂移更有效：总平方半径具有恒定漂移。

再记 $h(\lambda)=\prod_{i<j}(\lambda_j-\lambda_i)$、$F=\log h$、$s_i=\partial_iF=\sum_{j\ne i}(\lambda_i-\lambda_j)^{-1}$。计算得
$$
\sum_i\partial_{ii}F=-2\sum_{i<j}(\lambda_i-\lambda_j)^{-2},\qquad
\sum_i s_i^2=2\sum_{i<j}(\lambda_i-\lambda_j)^{-2}.
\tag{164.4}
$$
第二式的交叉项按三个不同指标分组，使用恒等式
$$
\frac1{(a-b)(a-c)}+\frac1{(b-a)(b-c)}+\frac1{(c-a)(c-b)}=0
$$
（通分后分子为 $(b-c)+(c-a)+(a-b)=0$）。故
$$
dF=dL+2(1-1/\beta)\sum_{i<j}\frac{dt}{(\lambda_i-\lambda_j)^2},\qquad
d\langle L\rangle=\frac4\beta\sum_{i<j}\frac{dt}{(\lambda_i-\lambda_j)^2},
\tag{164.5}
$$
其中 $L$ 是从零开始的连续局部鞅。在 $\beta=1$ 临界值漂移恰为零，在 $\beta>1$ 时非负。

## 164.4　奇异漂移并不导致有限时刻爆炸

**定理 164.3（全局强解与不碰撞，$\beta\ge1$）。** 对任意 $n\ge1$、$\beta\ge1$ 和确定性 $\lambda(0)\in\mathcal C_n$，方程 (164.2) 存在唯一全局强解，且几乎必然所有有限时刻的序关系始终严格保持。特别地，定理 164.2 的矩阵布朗特征值从简单谱出发也不会碰撞。

**证明。** 对 $n=1$ 方程是缩放布朗运动，结论直接。以下设 $n\ge2$。令 $\tau$ 为局部解的最大生存时间，$\tau_R$ 为首次 $S\ge R$（在生存时间内），$\tau_\epsilon$ 为相邻最小间隔首次不超过 $\epsilon$；取 $R>S(0),\epsilon>0$ 小于初始最小间隔。局部解在停止于 $T\wedge\tau_R\wedge\tau_\epsilon$ 前落在紧区域，平方半径鞅的二次变差率有界（由 (164.3)）。因此
$$
R\Pr(\tau_R\le T\wedge\tau_\epsilon)\le S(0)+(2n/\beta+n(n-1))T.
\tag{164.6}
$$
令 $\epsilon\downarrow0$，任何在生存期内达到半径边界的路径在紧致的这段时间上最小间隔正，故有相同上界针对 $\{\tau_R\le T,\tau_R<\tau\}$。若 $\tau\le T$ 且 $S$ 在 $[0,\tau)$ 无界，则必在 $\tau$ 前达到任意大 $R$；令 $R\to\infty$ 排除这一事件。

在 $S$ 有界的路径上，$F$ 在生存期内有确定于该路径半径界的有限上界，因为所有间隔都有上界。假设 $\tau\le T$，则解不能永远留在开序室的一个紧区域（局部延拓定理），所以存在一列时刻趋于 $\tau$，相邻最小间隔趋于零，沿此子列 $F\to-\infty$。由 (164.5)，$F-F(0)=L+A$，$A$ 单调不减。如果 $\langle L\rangle$ 在 $\tau$ 前趋于无穷，由连续局部鞅的布朗时间变换定理，$L$ 在该区间具有任意大的正向值（标准布朗运动在无穷时间的上极限为无穷），与 $F$ 上界矛盾；此处只需使用定理于局部停止并延拓布朗时间钟。若 $\langle L\rangle$ 具有有限极限，则 $L$ 在终点前有有限极限，因 $A\ge0$，$F$ 有有限下界，仍与子列趋于负无穷矛盾。因此在有界半径下也没有有限生存终点。令整数 $T\to\infty$，得到几乎必然的全局解和无碰撞，唯一性来自局部强唯一性。对矩阵情形亦可将停止于首次碰撞前的 (164.2) 视为这个局部解，由唯一性和延拓结论得首次碰撞几乎必然无穷。证毕。

这里只证明了 $\beta\ge1$ 的不碰撞方程；若 $\beta<1$，对数 Vandermonde 的有限变差项改为负，上述障碍函数论证不能沿用。

## 习题

[查看本章题解](SOLUTIONS.md#第一百六十四章)

<div data-mb-exercise="ch164-ex01">

**习题 164.1。** 取 $A=\operatorname{diag}(a,b)$ 且 $a<b$，$E=\left(\begin{smallmatrix}0&e\\\bar e&0\end{smallmatrix}\right)$。直接求 $A+sE$ 的两个特征值，核对 (164.1) 的二阶变分符号和常数。

</div>

<div data-mb-exercise="ch164-ex02">

**习题 164.2。** 对 Dyson 方程任意 $n,\beta\ge1$，计算质心 $\bar\lambda=n^{-1}\sum_i\lambda_i$ 的 SDE 及任意时刻的分布。为什么所有成对排斥不影响质心？

</div>

<div data-mb-exercise="ch164-ex03">

**习题 164.3。** 对 $n=2$，令 $R=(\lambda_2-\lambda_1)\sqrt\beta/2$。求其 SDE，识别 Bessel 过程的维数，并说明定理 164.3 的条件在 $n=2$ 时与该维数的关系。

</div>

<div data-mb-exercise="ch164-ex04">

**习题 164.4。** 对 $n=3$，取 $\lambda=(-1,0,2)$，显式计算 $(s_1,s_2,s_3)$ 和 $\sum s_i^2$，核对 (164.4)。

</div>

<div data-mb-exercise="ch164-ex05">

**习题 164.5。** 当 $\beta=2$，用矩阵布朗运动的 Frobenius 范数直接计算 $E\sum_i\lambda_i(t)^2$；与 (164.3) 的漂移核对。实对称 $\beta=1$ 的结果也作同样计算。

</div>
