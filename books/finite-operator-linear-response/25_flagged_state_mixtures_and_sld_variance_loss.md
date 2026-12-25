# 第二十五章　混合结果看起来一样，制备标签里可能还藏着多少信息

想象实验把两种制备方式交替使用，然后在记录里只留下输出，不再注明这一份是怎样制备的。即使两种方式各自对参数都很敏感，混合后的输出也可能一点不变。本章先把写在记录里的制备标签视为一个额外的经典坐标，算出标签频率和每种状态变化分别贡献的信息；再把这个坐标求和消掉，得到一条能逐项核对损失的公式。它把经典的分数条件方差推广到逐个制备分支的矩阵情形。

## 25.1　标签频率和各分支的变化可以分别计账

设 $p_j(\theta)>0$、$\sum_j p_j(\theta)=1$，且所有分支态 $\rho_j(\theta)$ 在同一有限维空间上严格正定。只在给定参数点记 $X_j=\dot\rho_j$，$L_j$ 为对应 SLD，$s_j=\dot p_j/p_j$。带标签的态与去掉标签的态分别是
$$
 \widehat\rho=\sum_j |j\rangle\langle j|\otimes p_j\rho_j,
 \qquad \rho=\sum_j p_j\rho_j.
$$
其中 $\{|j\rangle\}$ 是标签的正交基。点号始终是对同一个参数的导数，而不是对标签的差分。

**命题 25.1（标签态的信息分解）。** 标签态的 SLD 在第 $j$ 块为 $M_j=L_j+s_j I$，所以
$$
 \mathcal I_{\widehat\rho}(\dot{\widehat\rho})
 =\sum_j\frac{\dot p_j^{\,2}}{p_j}
    +\sum_j p_j\mathcal I_{\rho_j}(X_j).
\tag{25.1}
$$

**证明。** 第 $j$ 块的切向量是 $p_j X_j+\dot p_j\rho_j$。代入 SLD 方程，$M_j$ 正好给出这两项，且全矩阵的解唯一。平方取迹，交叉项 $2s_j\operatorname{Tr}(\rho_jL_j)=2s_j\operatorname{Tr}X_j=0$，剩下的就是两笔信息。$\square$

## 25.2　去掉标签所失去的平方差

**定理 25.2（混合信息的精确缺口）。** 令 $L$ 为无标签态 $\rho,\dot\rho$ 的 SLD，则
$$
 \mathcal I_{\widehat\rho}(\dot{\widehat\rho})-\mathcal I_\rho(\dot\rho)
 =\sum_j p_j\operatorname{Tr}\big[\rho_j(M_j-L)^2\big].
\tag{25.2}
$$
无损当且仅当所有 $M_j$ 在内部空间上等于同一个 $L$。若权重固定，得到 SLD 信息对态和切向量的共同凸性
$$
 \mathcal I_{\sum_jp_j\rho_j}\!\left(\sum_jp_j X_j\right)
 \le \sum_j p_j\mathcal I_{\rho_j}(X_j),
\tag{25.3}
$$
并且等号当且仅当所有分支 SLD 一致。

**证明。** 丢弃标签是部分迹，[第二十四章](24_sld_channel_information_loss_and_equality.md)给出的折回是 $I\otimes L$，它保留平方，故第二笔损失为零。第一笔按标签块展开，立刻得到 (25.2)。因 $p_j$ 与 $\rho_j$ 都严格正，任一非零的矩阵差都会对右式有严格正的贡献。若所有 $\dot p_j=0$，把 (25.1) 代回 (25.2) 就得到 (25.3) 及等号。$\square$

不能把 (25.3) 直接用于随着参数变化的权重，因为那会丢掉 $\dot\rho=\sum_j(p_j X_j+\dot p_j\rho_j)$ 中的第二项。有时参数只改变制备比例，一份内态都没变，却仍可从混合物里测到非零灵敏度。

## 25.3　即使两支都有信息，混合也可能把它全部遮住

例如 $|\theta|<1$，取两态 $\rho_\pm(\theta)=(I\pm\theta\sigma_z)/2$，权重恒为 $1/2$。逐支测 $\sigma_z$，各自信息都是 $1/(1-\theta^2)$；符号相反的是概率的一阶变化，而不是平方后的信息。混合态恒为 $I/2$，所以输出信息为零。带标签记录可以决定该往哪个方向读；去掉标签，两个相反方向彼此抵消。

若所有分支在一个固定基下与各自的切向量同时对角，记条件概率为 $q_{i|j}$，则 $(M_j)_{ii}=\partial_\theta\log(p_jq_{i|j})$。无标签分数 $L_{ii}$ 是这个联合分数在给定 $i$ 时的条件平均。式 (25.2) 此时正是这些条件方差的加权和，但一般的矩阵情形不需要假设这些算子可交换。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　显式算一遍完全抵消。** 对正文的两支 $\rho_\pm(\theta)$，按概率逐项算分支信息，并用 (25.2) 算损失。不妨在 $\theta\ne0$ 处计算。

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　只改变混合比例。** 设 $p_\pm=1/2\pm\theta$、$\rho_\pm=(I\pm a\sigma_z)/2$，$0<a<1$。在 $\theta=0$，求标签信息、无标签信息和损失。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　分支不同，但可以一点不丢。** 固定权重 $p_j$。若 $\rho_j(\theta)=\alpha_\theta\otimes\beta_j$，其中 $\beta_j$ 可以彼此不同、可不交换且不随 $\theta$ 变化，证明删去标签没有损失。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　经典条件方差从哪一步出现。** 在逐项对角的情形，证明 $L_{ii}$ 是联合分数条件在 $i$ 上的平均，并将无损条件写成概率语言。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　不删掉全部标签，只把几个并在一起。** 将原标签 $j$ 按互不重叠的非空组 $G_b$ 合并。写出新标签态，以及新旧标签之间的信息损失；用组内 SLD 表达何时无损。

</div>

[查看本章题解](SOLUTIONS.md#第二十五章)
