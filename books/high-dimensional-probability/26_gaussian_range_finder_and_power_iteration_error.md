# 第二十六章　高斯随机值域近似与幂迭代误差

大矩阵的奇异值分解能够给出最好的低秩近似，但在只允许少量矩阵乘向量运算时，直接计算所有奇异向量通常不经济。一个自然办法是用少数随机向量输入矩阵，把所得列张成的子空间当作近似值域。本章从奇异值分块和高斯旋转不变性出发，推导随机值域近似的确定性残差分解与期望 Frobenius 误差，解释额外采样的作用，并证明幂迭代如何借助谱间隔抑制尾部混入。

## 26.1 从随机输出构造正交投影

令 $A\in\mathbb R^{d\times n}$ 为确定矩阵，选目标秩 $r$，满足 $1\le r\le\min(d,n)$，以及过采样整数 $s\ge2$。取 $\Omega\in\mathbb R^{n\times(r+s)}$，元素独立标准正态，令
$$
 Y=A\Omega,\qquad P_Y\text{ 为 }Y\text{ 的列空间上的正交投影}.
$$
若 $Q$ 为该列空间的任一正交标准基矩阵，则 $P_Y=QQ^\top$；近似 $P_YA$ 秩至多 $r+s$，不一定至多 $r$。这与直接计算秩 $r$ 的截断奇异值分解不同。

选取完整奇异值分解 $A=U\Sigma V^\top$。将前 $r$ 个奇异值和剩余部分分开，写
$$
 \Sigma=\begin{pmatrix}\Sigma_1&0\\0&\Sigma_2\end{pmatrix},
 \qquad V^\top\Omega=\begin{pmatrix}\Omega_1\\\Omega_2\end{pmatrix}.
$$
其中 $\Sigma_1$ 为 $r\times r$ 对角阵，$\Omega_1$ 是 $r\times(r+s)$，$\Sigma_2$ 可为矩形。假设 $\sigma_r(A)>0$ 以保证 $\Sigma_1$ 可逆；若 $r$ 已超过矩阵真实秩，则高斯输入几乎必然张成整个真实值域，误差为零。理由是旋转到非零奇异值对应的坐标后，相关高斯块有至少同样多的列且几乎必然行满秩。

## 26.2 确定性误差由两个部分组成

**定理 26.1（随机值域的确定性残差界）。** 对任意给定 $\Omega$，若 $\Omega_1$ 行满秩且 $\Sigma_1$ 可逆，则
$$
 \|(I-P_Y)A\|_{\mathrm F}^2
 \le \|\Sigma_2\|_{\mathrm F}^2+
 \|\Sigma_2\Omega_2\Omega_1^\dagger\|_{\mathrm F}^2.
 \tag{26.1}
$$
这里 $\Omega_1^\dagger=\Omega_1^\top(\Omega_1\Omega_1^\top)^{-1}$ 是满行秩矩阵的 Moore–Penrose 伪逆。

**证明。** 在 $U$ 坐标中，$Y$ 的列空间由
$$
 \begin{pmatrix}\Sigma_1\Omega_1\\\Sigma_2\Omega_2\end{pmatrix}
$$
张成。右乘 $\Omega_1^\dagger$，得到其列空间中的 $r$ 列矩阵
$$
 Z=\begin{pmatrix}\Sigma_1\\\Sigma_2\Omega_2\Omega_1^\dagger\end{pmatrix},
$$
因为 $\Omega_1\Omega_1^\dagger=I_r$。以 $Z$ 的前 $r$ 列和剩余全零列组成矩阵
$$
 C=\begin{pmatrix}\Sigma_1&0\\
 \Sigma_2\Omega_2\Omega_1^\dagger&0
 \end{pmatrix}.
$$
它的每列都在 $U^\top\operatorname{ran}Y$ 中。对 $\Sigma$ 各列分别作正交投影，是该子空间内平方欧氏距离的最小者；故所有列平方误差之和不大于使用 $C$ 时的误差。差矩阵 $\Sigma-C$ 的两个非零块分别是 $-\Sigma_2\Omega_2\Omega_1^\dagger$ 与 $\Sigma_2$，Frobenius 平方相加即（26.1）。正交左右乘法不改变 Frobenius 范数，所以回到原坐标同样成立。

右侧首项是目标秩 $r$ 的尾部能量（最佳秩 $r$ 近似的平方 Frobenius 误差）。第二项量化随机混合导致前 $r$ 个方向不能完全从其余方向中分离所增加的误差。使用 $r+s$ 列而非恰好 $r$ 列，是为了控制这个第二项。

## 26.3 高斯过采样给出精确的期望系数

**引理 26.2（高斯满行秩块伪逆的二阶矩）。** 令 $G$ 为 $r\times(r+s)$ 的独立标准正态矩阵，$s>1$。则 $G$ 几乎必然行满秩，并且
$$
 \mathbb E\|G^\dagger\|_{\mathrm F}^2=\frac r{s-1}.
 \tag{26.2}
$$

**证明。** 各行独立具有连续联合密度，按序每行落入前几行张成的真子空间的概率为零，故满行秩。伪逆公式给 $\|G^\dagger\|_{\mathrm F}^2=\operatorname{tr}((GG^\top)^{-1})$。对任一行 $g_i$ 分块，该逆 Gram 矩阵的第 $i$ 个对角元是 $g_i$ 投影到其他 $r-1$ 行正交补的平方长度的倒数（由 Schur 补）。条件于其他行，正交补维数为 $(r+s)-(r-1)=s+1$，而 $g_i$ 独立标准高斯，故平方长度服从 $\chi_{s+1}^2$，条件规律不依赖其他行。对 $\chi_d^2$，当 $d>2$，逆的期望为 $1/(d-2)$，可由 Gamma 密度直接积分。逐一求和给 $r/(s-1)$。若 $s=0$ 或 $s=1$，逆矩的期望均发散，所以第二式不能在这些过采样数上使用。

**定理 26.3（期望 Frobenius 随机近似界）。** 在本章高斯随机输入下，若 $s\ge2$，
$$
 \mathbb E\|(I-P_Y)A\|_{\mathrm F}^2
 \le \left(1+\frac r{s-1}\right)
 \sum_{j>r}\sigma_j(A)^2 .
 \tag{26.3}
$$

**证明。** 由于 $V$ 正交，$V^\top\Omega$ 的列仍为独立标准高斯向量，高斯块 $\Omega_1,\Omega_2$ 的元素全部独立。特别 $\Omega_1$ 行满秩几乎必然，故（26.1）可用。条件于 $\Omega_1$，令 $B=\Omega_1^\dagger$，则
$$
 \mathbb E(\Omega_2BB^\top\Omega_2^\top\mid\Omega_1)
 =\|B\|_{\mathrm F}^2 I_{n-r}.
$$
逐项看，非对角元由不同行独立及中心化给零，对角元由同一行的标准高斯二阶矩恒等式给 $\operatorname{tr}(BB^\top)$。因此条件期望
$$
 \mathbb E(\|\Sigma_2\Omega_2B\|_{\mathrm F}^2\mid\Omega_1)
 =\|\Sigma_2\|_{\mathrm F}^2\|B\|_{\mathrm F}^2 .
$$
取总体期望并应用引理 26.2 完成证明。

**例题 26.4（增加列数与目标秩的比较）。** 若 $r=10,s=11$，期望平方误差不超过最佳秩十尾能量的两倍；若仍取 $r=10$ 而 $s=21$，因子变为 $1+10/20=1.5$。两种随机近似的秩至多分别为二十一、三十一，而非都只有十。若输出严格要求秩十，还须在已取得的子空间内进行小规模奇异值分解，并重新计入剩余的截断误差。

## 26.4 幂迭代借助较大的奇异值

设整数 $q\ge0$，令
$$
 Y_q=(AA^\top)^q A\Omega .
$$
它加强大的奇异值所对应的输出方向。实际采用多次矩阵及转置矩阵乘法时，通常会在中间正交化以避免浮点下小方向丢失；下述结论描述精确算术。

**定理 26.5（幂迭代的尾部间隔改进）。** 若 $\sigma_r>0$，记 $\rho=\sigma_{r+1}/\sigma_r$（若无剩余奇异值则尾能量为零），$0\le\rho\le1$。当 $q\ge1$，
$$
 \mathbb E\|(I-P_{Y_q})A\|_{\mathrm F}^2
 \le\left(1+\frac r{s-1}\rho^{4q}\right)
 \sum_{j>r}\sigma_j^2 .
 \tag{26.4}
$$
$q=0$ 时按（26.3）理解。

**证明。** 在奇异向量基中，$Y_q$ 的前后块分别是 $\Sigma_1^{2q+1}\Omega_1$ 和 $\Sigma_{2,q}\Omega_2$，其中 $\Sigma_{2,q}$ 是把矩形对角块的非零对角奇异值升为 $2q+1$ 次幂的矩阵。右乘 $\Omega_1^\dagger\Sigma_1^{-2q}$，得到值域内的列
$$
 \begin{pmatrix}
 \Sigma_1\\ \Sigma_{2,q}\Omega_2\Omega_1^\dagger\Sigma_1^{-2q}
 \end{pmatrix}.
$$
将剩余列置零，与定理 26.1 同理得到确定性平方误差界
$$
 \|\Sigma_2\|_{\mathrm F}^2+
 \|\Sigma_{2,q}\Omega_2\Omega_1^\dagger\Sigma_1^{-2q}\|_{\mathrm F}^2 .
$$
条件高斯期望给第二项的均值等于
$$
 \|\Sigma_{2,q}\|_{\mathrm F}^2
 \mathbb E\|\Omega_1^\dagger\Sigma_1^{-2q}\|_{\mathrm F}^2 .
$$
分别使用 $\|\Sigma_{2,q}\|_{\mathrm F}^2\le\sigma_{r+1}^{4q}\|\Sigma_2\|_{\mathrm F}^2$ 与 $\|\Omega_1^\dagger\Sigma_1^{-2q}\|_{\mathrm F}^2\le\sigma_r^{-4q}\|\Omega_1^\dagger\|_{\mathrm F}^2$，得到（26.4）。若尾部为零，则残差本身为零，结论也成立。

在位置 $r$ 具有明显谱间隔时，$\rho<1$ 使额外项随幂迭代指数衰减；若 $\rho=1$，此界不声称幂迭代有改善。由于每提高一次 $q$ 就需要额外应用 $A^\top$ 和 $A$，应比较过采样的列数与增加矩阵遍数的成本。

## 26.5 小结：低秩值域控制来自尾能量与伪逆矩

随机高斯输出值域包含足够的信息来近似矩阵；其误差可分成理想截断尾部和随机块混入的附加项。高斯过采样让伪逆的二阶矩有限，并给出独立于原矩阵方向的显式系数。幂迭代在真正存在谱间隔的地方进一步降低附加项。下一章将此界用于估计半正定大矩阵的迹，通过先精算主要子空间、再随机估计余量来减少方差。

## 习题

[查看本章题解](SOLUTIONS.md#第二十六章)

<div data-mb-exercise="ch26-ex01">

**练习 26.1。** 令 $A=\operatorname{diag}(3,2,1)$、$r=1$，取确定输入 $\Omega=(1,1,0)^\top$。求（26.1）右侧的两项，并直接算投影后的平方 Frobenius 残差。

</div>

<div data-mb-exercise="ch26-ex02">

**练习 26.2。** 若 $G$ 为 $4\times7$ 独立标准正态矩阵，求期望 $\|G^\dagger\|_{\mathrm F}^2$；如果改为 $4\times5$，该期望是否有限？

</div>

<div data-mb-exercise="ch26-ex03">

**练习 26.3。** $r=20$，要求（26.3）的平方误差系数不超过 $1.5$。求最小过采样整数 $s$ 以及抽取的总列数。

</div>

<div data-mb-exercise="ch26-ex04">

**练习 26.4。** 某矩阵 $\sigma_r=4,\sigma_{r+1}=2$，取 $s=r+1$。给出 $q=0,1,2$ 时（26.4）中的附加误差系数，并说明多次迭代的成本。

</div>

<div data-mb-exercise="ch26-ex05">

**练习 26.5。** 用定理 26.3 和 Markov 不等式证明：对 $0<\delta<1$，随机平方残差不超过该期望上界除以 $\delta$ 的概率至少为 $1-\delta$；解释为何这不是关于秩 $r$ 本身的结论。

</div>
