# 第二十七章　半正定矩阵去除子空间后的迹估计与相对方差

在只允许矩阵乘向量的环境中，一个重要任务是估计半正定矩阵的迹，也就是所有方向能量的总和。直接随机符号探针的二阶误差依赖整张矩阵的 Frobenius 范数；若少数大特征值主导这个量，就可以先在用随机矩阵找到的主要子空间中精确计算其迹，再对剩下的矩阵做随机估计。本章证明这种分解保持无偏性，并由上一章的随机值域界得到相对误差平方的精确控制以及矩阵乘向量次数的量级。

## 27.1 从迹的随机恒等式开始

设 $A\in\mathbb R^{n\times n}$ 对称半正定，$\operatorname{tr}A=\tau\ge0$，只能方便地计算 $Av$。取随机符号向量 $\varepsilon\in\{-1,1\}^n$，各坐标独立等概率。

**引理 27.1（单个符号探针）。** 对任意确定实对称矩阵 $B$，
$$
 \mathbb E(\varepsilon^\top B\varepsilon)=\operatorname{tr}B,\qquad
 \operatorname{Var}(\varepsilon^\top B\varepsilon)
 =2\sum_{i\ne j}B_{ij}^2\le2\|B\|_{\mathrm F}^2 .
 \tag{27.1}
$$

**证明。** 对角项固定，因为 $\varepsilon_i^2=1$。不同坐标乘积均值零，故总期望为迹。去掉对角后的余项是 $2\sum_{i<j}B_{ij}\varepsilon_i\varepsilon_j$。不同无序对的符号积彼此正交：若两对不相同，总有至少一个坐标只出现一次，独立中心化给交叉期望零。各单对平方恒一，故方差为 $4\sum_{i<j}B_{ij}^2=2\sum_{i\ne j}B_{ij}^2$，从而得上界。这也是[第十五章](15_quadratic_energy_and_random_sign_trace.md)精确方差的基本形式。

直接对 $A$ 使用 $l$ 次独立符号探针，平均估计的方差至多 $2\|A\|_{\mathrm F}^2/l$。对于半正定矩阵，$\|A\|_{\mathrm F}^2$ 可以与 $\tau^2$ 同阶，所以只依赖这个界的相对方差通常是 $1/l$ 量级。

## 27.2 先精算一个子空间，再估算剩余

利用[上一章](26_gaussian_range_finder_and_power_iteration_error.md)的高斯随机值域：取 $\Omega$ 为 $n\times(r+s)$ 独立高斯矩阵，$s\ge2$，令 $Q$ 的列构成 $A\Omega$ 的列空间的正交标准基，$P=QQ^\top$。设 $B=(I-P)A(I-P)$。无论 $P$ 是否与 $A$ 交换，$B$ 都是对称半正定矩阵，因为其二次型为 $(I-P)x$ 在 $A$ 上的二次型。

**定义 27.2（去子空间的随机迹估计）。** 在取得 $Q$ 后，独立于前次高斯矩阵另取 $l\ge1$ 个独立随机符号向量 $\varepsilon_j$，定义
$$
 \widehat\tau=\operatorname{tr}(Q^\top A Q)
 +\frac1l\sum_{j=1}^l
 \varepsilon_j^\top(I-P)A(I-P)\varepsilon_j .
 \tag{27.2}
$$
第一项精确计算，第二项只探测正交补的残余矩阵。计算一个残余探针值只需应用一次 $A$：先取 $v=(I-P)\varepsilon_j$，再算 $v^\top Av$。

**定理 27.3（无偏性和条件方差）。** 对任何如此得到的投影，
$$
 \mathbb E(\widehat\tau\mid P)=\tau,\qquad
 \operatorname{Var}(\widehat\tau\mid P)=\frac2l\sum_{i\ne j} B_{ij}^2
 \le\frac2l\|(I-P)A\|_{\mathrm F}^2 .
 \tag{27.3}
$$
因此无条件也无偏，而且
$$
 \operatorname{Var}(\widehat\tau)\le
 \frac2l\,\mathbb E\|(I-P)A\|_{\mathrm F}^2 .
$$

**证明。** 循环迹性质与 $P^2=P$ 给
$$
 \operatorname{tr}(Q^\top A Q)=\operatorname{tr}(PA),\qquad
 \operatorname{tr}B=\operatorname{tr}(A(I-P)^2)
 =\tau-\operatorname{tr}(PA).
$$
给定 $P$，符号探针仍独立且满符号分布不变，所以（27.1）应用在固定 $B$ 上，平均方差除以 $l$，并与精算项相加给条件均值。正交投影算子范数至多一，故 $\|B\|_{\mathrm F}\le\|(I-P)A\|_{\mathrm F}$。最后全方差公式中条件均值乃确定常数 $\tau$，其自身没有方差，取条件方差期望即可。

这里不要求子空间是 $A$ 的不变子空间，也不需要迹分裂缺少交叉项的近似；迹恒等式是精确的。用来构造 $Q$ 的随机输入若又直接用于残余探针，则给定 $P$ 的探针分布改变，可能失去上述条件无偏性，因此两批随机数应独立。

## 27.3 由谱尾部得到相对误差平方

设 $A$ 的特征值为 $\lambda_1\ge\cdots\ge\lambda_n\ge0$。对半正定矩阵，奇异值即特征值。

**引理 27.4（以迹控制去掉前 $r$ 项的尾能量）。** 当 $1\le r<n$，
$$
 \sum_{j>r}\lambda_j^2\le\frac{\tau^2}{4r}.
 \tag{27.4}
$$

**证明。** 令 $c=\lambda_{r+1}$，则后面的特征值都不超过 $c$，故 $\sum_{j>r}\lambda_j^2\le c\sum_{j>r}\lambda_j$。前 $r$ 项都至少为 $c$，所以 $\sum_{j>r}\lambda_j\le\tau-rc$，从而尾平方和不超过 $c(\tau-rc)$。对任意 $c\ge0$，该二次函数的最大值为 $\tau^2/(4r)$，由配方或微分得到。

**定理 27.5（去子空间随机估计的相对方差）。** 若 $1\le r<n,s\ge2,l\ge1$、$\tau>0$，使用（27.2）的高斯值域，则
$$
 \frac{\operatorname{Var}(\widehat\tau)}{\tau^2}
 \le \frac{1+r/(s-1)}{2rl}.
 \tag{27.5}
$$
特别选 $s=r+1$，得相对方差至多 $1/(rl)$。

**证明。** 由定理 27.3 的无条件方差界和定理 26.3，
$$
 \operatorname{Var}(\widehat\tau)
 \le\frac2l\left(1+\frac r{s-1}\right)\sum_{j>r}\lambda_j^2 .
$$
如果 $\lambda_r>0$，这是直接代入；如果 $\lambda_r=0$，真实秩小于 $r$，高斯值域几乎必然已包含整个值域，残余 $B=0$，同样成立。再应用（27.4）并除以 $\tau^2$，即得（27.5）。选 $s=r+1$ 时括号为二。

若 $\tau=0$，因 $A$ 半正定必有 $A=0$，估计量恒零，不需要定义相对误差。若矩阵不是半正定，则正负谱值可能使迹极接近零而 Frobenius 范数很大；引理 27.4 此时不成立，不能据（27.5）声称相同相对保证。

**例题 27.6（相对方差与样本数的平衡）。** 取 $r=20,s=21,l=20$，则相对方差界为 $1/400$、相对标准差至多 $0.05$。构造随机输出使用四十一列，精算投影项最多需再四十一次矩阵乘向量，残余探针再二十次，共至多一百零二次。这个数量级不是所有矩阵的最优次数，只是该规则对所有半正定矩阵的统一保证。

## 27.4 通过独立复本得到高概率相对误差

**推论 27.7（一次估计的相对误差界）。** 设 $0<\epsilon<1$，采用 $s=r+1$，则
$$
 P(|\widehat\tau-\tau|>\epsilon\tau)\le\frac1{rl\epsilon^2}.
 \tag{27.6}
$$
特别地，取 $r=l=\lceil2/\epsilon\rceil$（当其小于 $n$ 时）可使失败概率不超过 $1/4$。

**证明。** 无偏性、（27.5）和 Chebyshev 不等式给（27.6）。选定的 $r,l$ 满足 $rl\epsilon^2\ge4$，即得常数失败概率。若维数过小以致 $r\ge n$，可直接用 $n$ 次坐标探针精确求迹；目标不是在此情况下强行构造更大的随机网格。

**定理 27.8（独立中位数提高可信度）。** 在 $r=l=\lceil2/\epsilon\rceil$、$s=r+1$ 的可用维数下，独立重复（27.2）共奇数 $M$ 次，令 $\widetilde\tau$ 为这些结果的中位数，则
$$
 P(|\widetilde\tau-\tau|>\epsilon\tau)\le(\sqrt3/2)^M .
 \tag{27.7}
$$
故取不小于 $\log(1/\delta)/\log(2/\sqrt3)$ 的奇数 $M$，可使失败概率不超过 $\delta$，使用的矩阵乘向量次数为 $O(\epsilon^{-1}\log(1/\delta))$。

**证明。** 每次完整随机估计独立，失败概率至多 $1/4$。若中位数不在 $[\tau(1-\epsilon),\tau(1+\epsilon)]$，至少半数结果失败。令失败指示量为 $I_j$，对任意 $u>0$，指数 Markov 界给
$$
 P\left(\sum_jI_j\ge M/2\right)
 \le e^{-uM/2}\prod_j\mathbb E e^{uI_j}
 \le\left[e^{-u/2}(3/4+e^u/4)\right]^M .
$$
取 $e^u=3$，括号为 $\sqrt3/2$，得到（27.7）。一次估计构造 $A\Omega$ 需 $r+s$ 个矩阵乘向量，精算 $\operatorname{tr}(Q^\top A Q)$ 至多再 $r+s$ 个，残余探针需 $l$ 个，所以至多 $2(r+s)+l=O(\epsilon^{-1})$；乘复本数即得总复杂度。若维数较小，用前述精确算法即可达到更少或相当的运算次数。

中位数通常不再继承单次估计的无偏性；其目标是高概率相对准确。若需要无偏估计，应使用单次规则或独立平均，并按相应方差界分析，不能将中位数的误差保证误当成无偏性。

## 27.5 小结：先消掉主谱，再让随机迹探针处理尾部

半正定谱的尾平方和可由总迹与去掉的特征值数控制。随机值域构造使我们不必显式计算所有特征向量，仍能获得适合迹估计的残余 Frobenius 界。精算主要子空间的迹再探测正交补，保留无偏性并把相对方差控制在 $1/(rl)$ 量级；独立复本的中位数可得到高概率保证。它与直接随机迹估计的差别来自子空间能量的去除，而不是给单个随机探针更大的权重。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 取 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，直接符号迹估计的可能值、均值与方差分别是多少？

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 对同一矩阵，令 $P$ 为第一坐标方向投影。用（27.2）且 $l=1$ 计算估计的分布，并解释为什么不要求 $P$ 与 $A$ 交换。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 若 $A$ 的前 $2r$ 个特征值相等且正，其余全为零，证明（27.4）的尾平方和界取到等号。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 对维数足够大的半正定矩阵，若目标相对误差 $\epsilon=0.1$、一次失败概率不超过 $1/4$，按推论 27.7 选取 $r,s,l$。计算一次最多矩阵乘向量次数；若要中位数失败概率不超过 $0.01$，选择满足（27.7）的最少奇数复本数。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 给出一个迹为零但非零的实对称矩阵，说明为什么在不具备半正定性时，定理 27.5 的相对方差论证不能直接使用。

</div>
