# 第五十二章　任意半正定收缩矩阵是否都定义了一种随机点集：有限行列式概率律的构造

第五十一章由有根森林的配分函数得到了一种行列式概率律，其多点包含概率是某个半正定收缩矩阵的主子式。本章把问题从特定图模型中抽象出来：任意有限 Hermitian 半正定收缩矩阵是否都能产生合法的随机子集？为什么它的谱 Bernoulli 表示不仅能描述总点数，还能构造完整的空间位置分布？我们先处理正交投影核，再用谱方向的独立随机选择得到一般核，最后建立正定余量时的精确集合概率公式。

## 52.1　包含概率能确定整个有限随机集合

设有限基集合 $E=\{1,\ldots,n\}$，$X\subseteq E$ 是随机子集。对 $S\subseteq E$，其包含概率为

$$
 q(S)=\mathbb P(S\subseteq X),\qquad q(\varnothing)=1.
$$

每个精确集合的概率可以写成

$$
 \mathbb P(X=S)
   =\mathbb E\prod_{i\in S}I_i\prod_{j\notin S}(1-I_j)
   =\sum_{T\subseteq E\setminus S}(-1)^{|T|}q(S\cup T),
 \tag{52.1}
$$

其中 $I_i=\mathbf1_{\{i\in X\}}$，展开最后的有限乘积即得。这说明只要一个合法概率律的全部包含概率已知，该律就被唯一确定。但任意设定 $q(S)$ 不一定给合法概率，因为 (52.1) 的结果可能为负，故构造时还须证明非负与总质量一。

**定义 52.1（有限 DPP）。** 对 $n\times n$ Hermitian 矩阵 $K$，若随机子集 $X$ 满足

$$
 \mathbb P(S\subseteq X)=\det K_{SS}\qquad(S\subseteq E),
 \tag{52.2}
$$

则称 $X$ 为核 $K$ 的行列式点过程（determinantal point process, DPP）。$K_{SS}$ 表示由行列集合 $S$ 得到的主子矩阵，空行列式约定为一。这里的核仅描述有限的子集概率律，允许 $K$ 有复元素；Hermitian 及后文的半正定条件确保所得概率为实数。

如果此概率律存在，则联立有限多项式恒等式

$$
 \mathbb E\prod_{i=1}^n(1+t_i I_i)
       =\sum_{S\subset E}\det K_{SS}\prod_{i\in S}t_i
       =\det(I+D_tK)
 \tag{52.3}
$$

成立，其中 $D_t=\operatorname{diag}(t_1,\ldots,t_n)$。第一式来自乘积展开，最后一式来自行列式对行的多线性展开：选出 $D_tK$ 的 $S$ 行、其余用恒等矩阵的行，贡献恰为这些 $t_i$ 的乘积及对应主子式。反之，若某个合法随机子集满足 (52.3)，比较多项式系数即得 (52.2)。

## 52.2　正交投影核由行列式平方产生

先设 $K=UU^*$，其中 $U$ 是 $n\times r$ 复矩阵，列正交归一即 $U^*U=I_r$（$0\le r\le n$）。这使 $K$ 是秩 $r$ 的正交投影。对每个 $r$ 元子集 $S$，记 $U_S$ 为取 $S$ 行得到的方阵。

**定理 52.2（投影 DPP 的存在及精确概率）。** 在所有 $r$ 元子集上定义

$$
 \mathbb P(X=S)=|\det U_S|^2\quad (|S|=r),\qquad
 \mathbb P(X=S)=0\quad(|S|\ne r),
 \tag{52.4}
$$

则这是合法概率律，且其包含核为 $K=UU^*$。若 $r=0$，它使空集以概率一发生。

**证明。** 非负性显然。由 Cauchy–Binet 公式，

$$
 \sum_{|S|=r}|\det U_S|^2=\det(U^*U)=1,
$$

所以确实归一。对任意 $t_i$，把其乘到被选中行的权重，仍由 Cauchy–Binet，

$$
 \begin{aligned}
 \mathbb E\prod_i(1+t_iI_i)
 &= \sum_{|S|=r}|\det U_S|^2\prod_{i\in S}(1+t_i)\\
 &=\det\bigl(U^*(I+D_t)U\bigr)
   =\det(I_r+U^*D_tU)
   =\det(I_n+D_t UU^*).
 \end{aligned}
$$

最后一步为 Sylvester 行列式恒等式，$\det(I+AB)=\det(I+BA)$，允许两个单位矩阵尺寸不同。由 (52.3) 比较系数，得到包含核为 $K$。若 $r=0$，所有公式按空矩阵、空积和空行列式约定仍成立。证毕。

当 $r=1$，$U$ 只有一个单位向量列 $u$，该方法只取一个位置，$\mathbb P(X=\{i\})=|u_i|^2$。当 $r=n$，$U$ 为酉矩阵，全部 $n$ 个点同时被选中的概率是 $|\det U|^2=1$。中间的秩则将固定大小的随机子集从行列式平方自然地产生；某些 $U_S$ 奇异的集合概率为零。

## 52.3　一般正收缩核：先随机选择谱方向

现在设 $0\preceq K\preceq I$，即 $K=K^*$、$K$ 与 $I-K$ 均半正定。由谱分解，

$$
 K=\sum_{j=1}^n\theta_j u_j u_j^*,\qquad
             0\le\theta_j\le1,
$$

其中 $(u_j)$ 是全体空间的一组正交归一基。独立抽取 $Y_j\sim\operatorname{Bernoulli}(\theta_j)$，令随机谱指标集 $J=\{j:Y_j=1\}$。条件于 $J$，取投影核 $P_J=\sum_{j\in J}u_j u_j^*$ 的 (52.4) 点集分布。如此构造出的无条件随机子集便是一般核的 DPP。

**定理 52.3（任意半正定收缩核的存在及谱混合）。** 对任意 Hermitian $0\preceq K\preceq I$，上述构造给出唯一满足包含概率 (52.2) 的概率律。其总点数具有分布

$$
 |X|\overset{\rm law}=\sum_{j=1}^nY_j.
 \tag{52.5}
$$

**证明。** 该谱混合条件于任意 $J$ 都是合法概率律，故总体构造合法。记 $U$ 为全部 $u_j$ 构成的酉矩阵。对固定 $S\subseteq E$，按列取 $J$、按行取 $S$ 得矩阵 $U_{S,J}$。由定理52.2和 Cauchy–Binet，

$$
 \mathbb P(S\subseteq X\mid J)=\det((P_J)_{SS})
   =\sum_{\substack{B\subseteq J\\|B|=|S|}}
                    |\det U_{S,B}|^2.
 \tag{52.6}
$$

当 $|J|<|S|$ 时右边为空和零（此时矩阵秩不足），当 $S=\varnothing$ 时空子式贡献一。现在对 $J$ 取期望；由于各谱 Bernoulli 独立，$\mathbb P(B\subseteq J)=\prod_{j\in B}\theta_j$。所以

$$
 \mathbb P(S\subseteq X)
   =\sum_{\substack{B\subseteq E\\|B|=|S|}}
       |\det U_{S,B}|^2\prod_{j\in B}\theta_j
   =\det K_{SS},
$$

最后再次使用 Cauchy–Binet 于 $K_{SS}=(U\operatorname{diag}(\sqrt{\theta}))_S(U\operatorname{diag}(\sqrt{\theta}))_S^*$。由 (52.1)，包含概率唯一决定整个分布，故结果与谱基在重本征空间中的选择无关。条件于 $J$，根据 (52.4)，$|X|$ 恒等于 $|J|$，于是得 (52.5)。证毕。

由 (52.5) 可重新得到 $\mathbb E|X|=\operatorname{tr}K$，方差为 $\operatorname{tr}(K-K^2)$；这些与前一章森林根数的谱表示一致。现在更强的是，我们给了完整的随机位置构造，并建立了对任意半正定收缩核的存在性。谱索引 Bernoulli 的独立性并不意味着最终空间位置 $I_i$ 独立。

## 52.4　严格小于单位时的 L-ensemble

如果 $I-K$ 正定，即所有 $\theta_j<1$，定义

$$
 L_0=K(I-K)^{-1}.
 \tag{52.7}
$$

这里的 $L_0$ 是概率律的辅助矩阵，区别于此前图的 Laplace 矩阵。由于 $K$ 与 $I-K$ 的逆可同时谱对角化，$L_0$ Hermitian 半正定，其特征值为 $\theta_j/(1-\theta_j)$。

**定理 52.4（严格收缩时的精确集合概率）。** 在上述条件下，核 $K$ 的 DPP 满足

$$
 \mathbb P(X=S)=\frac{\det (L_0)_{SS}}{\det(I+L_0)}
                   \quad(S\subseteq E).
 \tag{52.8}
$$

反过来任意半正定 Hermitian 矩阵 $L_0$ 通过这个式子定义一个合法 DPP，核为 $K=L_0(I+L_0)^{-1}$。

**证明。** $\det (L_0)_{SS}\ge0$ 由其主子矩阵半正定知，$\det(I+L_0)>0$。由主子式展开，所有 $\det (L_0)_{SS}$ 之和恰为 $\det(I+L_0)$，故 (52.8) 定义一个概率律。对该概率律，

$$
 \begin{aligned}
 \mathbb E\prod_i(1+t_i I_i)
 &=\frac{\det(I+(I+D_t)L_0)}{\det(I+L_0)}\\
 &=\det\bigl(I+D_t L_0(I+L_0)^{-1}\bigr).
 \end{aligned}
$$

第一步来自按行展开主子式，每个选中行乘 $(1+t_i)$；第二步通过矩阵恒等式
$I+(I+D_t)L_0=[I+D_tL_0(I+L_0)^{-1}](I+L_0)$ 及行列式乘法。由 (52.3)，该概率律的核就是 $L_0(I+L_0)^{-1}$，它半正定且严格小于单位（谱值 $\lambda/(1+\lambda)$）。把 (52.7) 代入该式，推得相应核还原为 $K$。由定理52.3 的唯一性，得到同一 DPP。证毕。

注意当 $K$ 有本征值一时，$I-K$ 不可逆，(52.7) 不能直接使用；这种情况可能有某个确定被选的谱模式，但概率律仍由定理52.3构造。比如秩 $r>0$ 的投影核恰取 $r$ 个点，空集概率为零；而有限半正定 $L_0$ 的 (52.8) 给空集概率 $1/\det(I+L_0)>0$，可见投影情形不能无条件用有限的同一表达描述。

**小结。** 有限 Hermitian 半正定收缩核给唯一合法的 DPP，投影情形用行列式平方归一，一般情形由独立谱 Bernoulli 指标混合。严格收缩时可用辅助半正定矩阵的主子式直接写精确集合概率。这些构造为下一章讨论点的加入、排除及边缘化后的核打下基础。

## 习题

<div data-mb-exercise="ch52-ex01">

给定二点随机集的包含概率 $q(\{1\})=1/2,q(\{2\})=1/3,q(\{1,2\})=1/6$，由 (52.1) 求全部四个集合的精确概率。

</div>

<div data-mb-exercise="ch52-ex02">

设 $u=(1/\sqrt2,1/\sqrt2,0)^{\mathsf T}$，$K=uu^*$。求其投影 DPP 的全部非零集合概率，并核对二点包含概率为零。

</div>

<div data-mb-exercise="ch52-ex03">

设 $K=\operatorname{diag}(1,1/2,0)$。由定理52.3 给出谱指标混合产生的随机集合分布，并计算总点数的期望与方差。

</div>

<div data-mb-exercise="ch52-ex04">

设 $L_0=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，求 (52.8) 下四个精确集合概率。再计算 $K=L_0(I+L_0)^{-1}$，从核的二阶主子式独立核对两点同时选中的概率。

</div>

<div data-mb-exercise="ch52-ex05">

设 $K$ 为秩二正交投影（基集合大小 $n\ge2$）。解释为何其 DPP 的空集概率为零，并证明不存在任何有限半正定 $L_0$ 通过 (52.8) 描述相同概率律。

</div>
