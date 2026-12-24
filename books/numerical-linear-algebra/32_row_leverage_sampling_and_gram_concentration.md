# 第三十二章　不是所有的行都同样重要：杠杆分数与随机抽行

第三十章的高斯压缩会把原矩阵的不同行混合到一起。对于本来稀疏的矩阵，这种混合可能反而产生稠密的数据。如果我们希望保留少量原来的行，再适当地放大所选的行，就需要回答另一个问题：哪些行对整个列空间的长度有更大贡献？仅凭原来的行长度选择也不够，因为同一列空间可以用尺度相差很大的不同基底表示。本章利用正交投影确定与基底无关的抽样权重，再研究有限抽样造成的 Gram 矩阵误差。最后要区分两类保证：对整个列空间同时保持长度，以及平方 Frobenius 意义下的平均波动。

## 32.1 从行长度到列空间的杠杆分数

给定实矩阵 $A\in\mathbb R^{m\times n}$，秩为 $d>0$。取其列空间的一组正交单位基，组成 $U\in\mathbb R^{m\times d}$，所以 $U^TU=I_d$。记第 $i$ 行为 $u_i^T$。定义行杠杆分数（row leverage score）

$$
 \ell_i=\|u_i\|_2^2=e_i^T UU^Te_i .
$$

**命题 32.1（杠杆分数的基本性质）。** 对所有行有 $0\le\ell_i\le1$、$\sum_i\ell_i=d$，而且 $\ell_i$ 只取决于列空间。若 $A$ 满列秩并且第 $i$ 行为 $a_i^T$，则
$$
 \ell_i=a_i^T(A^TA)^{-1}a_i.
$$
更一般地，它等于该式中以 Moore–Penrose 伪逆替代逆矩阵所得的值。

**证明。** $P=UU^T$ 是列空间的唯一正交投影，因此 $\ell_i=\|Pe_i\|_2^2\le\|e_i\|_2^2=1$，且 $\sum_i\ell_i=\operatorname{tr}P=d$。若 $A$ 满列秩，$A(A^TA)^{-1/2}$ 的列已标准正交，故
$$
 P=A(A^TA)^{-1}A^T .
$$
一般情况使用薄奇异值分解 $A=U\Sigma V^T$（只含正奇异值），从 $(A^TA)^\dagger=V\Sigma^{-2}V^T$ 立即得到 $A(A^TA)^\dagger A^T=UU^T$。取对角元即得公式。

例如，矩阵

$$
 A=\begin{bmatrix}1&0\\1&0\\0&\eta\end{bmatrix},
 \qquad \eta>0,
$$

的列空间有正交基 $(1,1,0)^T/\sqrt2$ 和 $(0,0,1)^T$，其杠杆分数是 $(1/2,1/2,1)$。即使第三行长度趋向于零，它依旧是唯一含有第二个列空间方向的行。按行长度平方抽样可能几乎永远忽略这一方向；按杠杆分数抽样则有一半概率选到它。

## 32.2 加权抽行与无偏 Gram 矩阵

在概率向量 $p=(p_1,\ldots,p_m)$ 上独立抽取 $s$ 个行指标 $i_1,\ldots,i_s$，允许重复。要求每个 $\ell_i>0$ 的行都有 $p_i>0$。定义 $S\in\mathbb R^{s\times m}$ 的第 $j$ 行是 $e_{i_j}^T/\sqrt{sp_{i_j}}$。零概率指标不参与抽样，不需要计算其倒数。令

$$
 G=U^TS^TSU=\frac1s\sum_{j=1}^s X_j,\qquad
 X_j=\frac{u_{i_j}u_{i_j}^T}{p_{i_j}}.
$$

因为 $\mathbb E X_j=\sum_i u_iu_i^T=I_d$，所以 $\mathbb E G=I_d$。这只保证平均值正确，不保证一次具体抽样所得矩阵接近单位矩阵。

**命题 32.2（均方误差与最优重要性权重）。** 有精确恒等式
$$
 \mathbb E\|G-I_d\|_F^2
 =\frac1s\left(\sum_{i:p_i>0}\frac{\ell_i^2}{p_i}-d\right).
$$
在允许的概率向量中，右边最小值为 $(d^2-d)/s$，取 $p_i=\ell_i/d$ 即可达到。

**证明。** 独立且均值为零的 $X_j-I_d$ 使不同项的 Frobenius 内积期望为零。又因为秩一矩阵 $u_iu_i^T$ 的 Frobenius 范数平方为 $\ell_i^2$，
$$
 \mathbb E\|X_j-I_d\|_F^2
 =\mathbb E\operatorname{tr}(X_j^2)-d
 =\sum_{i:p_i>0}\frac{\ell_i^2}{p_i}-d.
$$
求均值矩阵的误差即给第一式。Cauchy–Schwarz 不等式给
$$
 d^2=\left(\sum_{i:p_i>0}\frac{\ell_i}{\sqrt{p_i}}\sqrt{p_i}\right)^2
 \le\sum_{i:p_i>0}\frac{\ell_i^2}{p_i},
$$
在 $p_i=\ell_i/d$ 时取等。若为某些零杠杆行分配正概率，就浪费了抽样机会，除非重新把有效概率质量全用于正杠杆行，否则不能达到此最小值。

## 32.3 从均方保证到同时保持所有方向

定义单次矩阵贡献的上界
$$
 R=\max_{i:p_i>0}\frac{\ell_i}{p_i}.
$$
因 $\sum_i p_i(\ell_i/p_i)=d$，有 $R\ge d$。选精确的杠杆权重时 $R=d$；只需知道 $p_i\ge\beta\ell_i/d$（$0<\beta\le1$），也能得到 $R\le d/\beta$。

**定理 32.3（加权抽行的谱集中）。** 对 $0<\varepsilon<1$，
$$
 \mathbb P\bigl(\|G-I_d\|_2\ge\varepsilon\bigr)
 \le 2d\exp\left(-\frac{s\varepsilon^2}{3R}\right).
$$
因此若 $s\ge 3R\varepsilon^{-2}\log(2d/\delta)$，则以至少 $1-\delta$ 的概率对所有 $x\in\mathbb R^n$ 同时成立
$$
 (1-\varepsilon)\|Ax\|_2^2\le\|SAx\|_2^2
 \le(1+\varepsilon)\|Ax\|_2^2.
$$

**证明。** 使用 Golden–Thompson 迹不等式：对于 Hermitian 矩阵 $H,K$，$\operatorname{tr}e^{H+K}\le\operatorname{tr}(e^He^K)$。这里说明如何在期望矩阵恰为单位阵的特殊情况下使用它，而不把一般的矩阵乘积误当成可交换的量。因为 $0\preceq X_j\preceq RI_d$，由实指数函数的弦线界以及谱分解，对任意实数 $\theta$，
$$
 e^{\theta X_j}\preceq I_d+
              \frac{e^{\theta R}-1}{R}X_j.
$$
取期望，右侧成为标量矩阵；进一步应用 $1+x\le e^x$，得
$$
 \mathbb E e^{\theta X_j}\preceq
          \exp\left(\frac{e^{\theta R}-1}{R}\right) I_d.
$$
对 $\operatorname{tr}\exp(\theta\sum_j X_j)$，先固定前 $s-1$ 项，使用迹不等式，利用独立性对最后一项取期望。注意若 $L\succeq0$ 且 $M\preceq cI$，则 $\operatorname{tr}(LM)\le c\operatorname{tr}L$。逐项重复给
$$
 \mathbb E\operatorname{tr}\exp\left(\theta\sum_j X_j\right)
 \le d\exp\left(\frac{s(e^{\theta R}-1)}{R}\right).
$$
选 $\theta=\log(1+\varepsilon)/R>0$，对最大特征值事件使用 Markov 不等式，得
$$
 \mathbb P(\lambda_{\max}(G)\ge1+\varepsilon)
 \le d\exp\left(-\frac{s}{R}h_+(\varepsilon)\right),
 \quad h_+(t)=(1+t)\log(1+t)-t.
$$
同样选 $\theta=\log(1-\varepsilon)/R<0$，此时最小特征值在指数函数下变成最大值，给下尾估计
$$
 \mathbb P(\lambda_{\min}(G)\le1-\varepsilon)
 \le d\exp\left(-\frac{s}{R}h_-(\varepsilon)\right),
 \quad h_-(t)=(1-t)\log(1-t)+t.
$$
在 $0\le t<1$ 时，$\log(1+t)\ge2t/(2+t)\ge2t/3$（第一步对差求导可证），且 $-\log(1-t)\ge t$。积分得到 $h_+(t)\ge t^2/3$、$h_-(t)\ge t^2/2$。合并两个事件即得谱集中界。最后每个 $Ax$ 均可以唯一写成 $Uz$，而 $\|Uz\|_2^2=\|z\|_2^2$、$\|SUz\|_2^2=z^TGz$，故一次谱界同时保证全部方向。

Tropp 的矩阵集中理论给出了更一般的 Chernoff 不等式。这里的简化证明只需要 Golden–Thompson 不等式和每个随机矩阵项的期望恰为 $I_d$；对任意非标量期望不要直接复用逐项标量化公式。

## 32.4 最小二乘需要保住的空间

如果目的是求压缩后的最小二乘解，第三十章表明应控制 $\operatorname{span}(\operatorname{ran}A,b)$，而不是仅仅控制 $\operatorname{ran}A$。只根据 $A$ 的杠杆分数抽样，可能丢失与右端项有关的方向。若先精确地找到残差正交分量 $b-Ax_*$，就能将这个新方向和原列空间一起定义所需的权重；也可直接对增广矩阵 $[A\ b]$ 计算杠杆分数，不必先求最小二乘解。

另一方面，如果只希望从 $SA$ 构造预条件器，原列空间就足够。若先作压缩 QR 分解再回到完整矩阵进行迭代，第三十章的条件数界仍成立。抽样分布可以由近似杠杆分数的可靠上界确定，但样本量必须随近似失真的最坏情况增大，不能仅因为估计的权重看起来均匀就假定各方向同样受保护。

进一步阅读：Joel A. Tropp, [An Introduction to Matrix Concentration Inequalities](https://tropp.caltech.edu/books/Tro14-Introduction-Matrix-FnTML-rev.pdf)，第 5 章给出矩阵 Chernoff 界及其应用。本章是对同分布秩一随机 Gram 矩阵的直接推导。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　基底无关的分数。** 对第 32.1 节的三行矩阵计算正交投影及杠杆权重。若仅按行范数平方抽样，完全没抽到第三行的概率是多少？固定样本数时考察 $\eta\downarrow0$。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　交换概率的误差代价。** 令 $U=I_2$，分别取 $p=(1/2,1/2)$ 和 $p=(1/4,3/4)$，计算 $R$ 与均方 Frobenius 误差。比较两种概率对样本数的影响。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　均匀抽行与相干性。** 定义 $\mu=(m/d)\max_i\ell_i$。证明 $1\le\mu\le m/d$。若用均匀概率 $p_i=1/m$，根据定理 32.3 写出充分样本界；与精确杠杆抽样相比会多出什么因子？

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　列空间保住了，右端项却没保住。** 取 $A=(1,1)^T$、$b=(1,-1)^T$。令 $S=\sqrt2(1,0)$。验证 $S$ 精确保住了 $A$ 的列空间，但压缩最小二乘解与原解不同，并求两个解的原问题残差。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　必须看见全部方向。** 令 $U=I_d$（$d\ge2$），使用精确杠杆权重。若 $s<d$，说明为何谱误差一定至少为一。再用遗漏某个固定方向的概率给出失败概率的下界，并写出使该下界不超过 $\delta$ 所需的必要样本条件。

</div>

[本章习题解答](SOLUTIONS.md#第三十二章)
