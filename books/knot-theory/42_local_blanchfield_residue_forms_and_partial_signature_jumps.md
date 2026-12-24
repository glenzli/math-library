# 第四十二章　分式链接配对在单位圆根附近的剩余式，为什么恰好读出签名跳跃

上一章通过 Hermitian 矩阵的解析合同计算了签名跳：奇消失阶的方向跨根变号，偶消失阶的方向只在根点暂时归零。然而这些方向的正负符号也能从 Alexander 模上的分式链接配对直接读取。我们将把 Laurent 关系限制在一个单位圆根附近，将高阶扭模按零点幂次分层；在每一层取适当分式系数，得到一个普通有限维 Hermitian 形式。它的签名恰是该消失阶上的符号数据，并给出重根处完整跳跃公式。

## 42.1 将 Laurent 呈示限制在一个单位圆根附近

沿用[第三十九章](39_seifert_blanchfield_pairing_and_s_equivalence.md)的列呈示与配对符号。令 $\Lambda=\mathbb Z[t,t^{-1}],\,M(t)=V-tV^{\mathsf T}$，Alexander 模 $A=\operatorname{coker}M$，分式配对矩阵为

$$
B(t)=(t-1)M(t)^{-1}.
$$

固定 $\omega_0=e^{i\theta_0}\ne1$，取与上一章相同的局部参数 $s$，以 $t=\omega_0 e^{is}$ 将 Laurent 多项式送到收敛幂级数环 $R=\mathbb C\{s\}$，对合为系数共轭且固定 $s$。因为 $\overline{\omega_0}=\omega_0^{-1}$，此环映射与原来的 $t\mapsto t^{-1}$ 对合相容。非零有理函数由此解释为亚纯芽；记 $K$ 为 $R$ 的分式域，$K/R$ 表示亚纯芽模解析芽。每个类可用有限的负次 Laurent 展开（主部）唯一表示。

将原呈示关系的系数用此环映射替换，得到局部 Alexander 模

$$
A_{\omega_0}=R^{2g}/M(\omega_0 e^{is})R^{2g}.
$$

在该模上仍以 $x^*B y$ 模去 $R$ 定义局部配对 $\mathcal B_{\rm loc}$，良定义性由第三十九章同样的矩阵恒等式给出。这是对呈示与配对的局部化计算，并非要求原来的整 Laurent 商向此局部商的映射一定单射。

现在局部 Hermitian 矩阵为 $H(s)=(1-\overline t)M(t)$，$1-\overline t$ 在 $s=0$ 非零，故与 $M$ 有完全相同的关系像，于是可直接写 $A_{\omega_0}=\operatorname{coker}_R H$。同时

$$
(t-1)M^{-1}
=(t-1)(1-\overline t)H^{-1}
=-\rho(s)H^{-1},\qquad
\rho(s)=2-t-\overline t.
\tag{42.1}
$$

$\rho(s)$ 在实参数上等于 $|1-t|^2$，其零点值严格正，所以是正实解析单位。这个负号尤其重要：本章采用第三十九章配对符号，最终签名跳跃恰与某些剩余配对签名相反。

## 42.2 对角局部模与归一化分式配对

由[第四十一章](41_hermitian_germ_diagonalization_and_multiple_signature_jumps.md)，可取解析可逆矩阵 $P$ 使 $D=P^*HP=\operatorname{diag}(\varepsilon_i s^{k_i})$。映射

$$
\operatorname{coker}_R D\longrightarrow\operatorname{coker}_R H,\qquad
[x]\longmapsto[(P^*)^{-1}x]
$$

良定义且有逆，因为 $(P^*)^{-1}D=HP$。该映射将 $H^{-1}$ 配对变为 $D^{-1}$，确切地 $((P^*)^{-1}x)^* H^{-1}(P^*)^{-1}y=x^*D^{-1}y$。所以局部模和配对分解为

$$
A_{\omega_0}\cong\bigoplus_{k_i>0} R/(s^{k_i}),\qquad
\mathcal B_{\rm loc}\text{ 对各生成元的自配对为 }
-\rho(s)\varepsilon_i s^{-k_i}\pmod R .
$$

$k_i=0$ 的关系为单位，没有模贡献。由于 $\rho$ 是正实解析单位，可以在每个循环模上将生成元乘 $\rho^{-1/2}$（取零点正的解析平方根），这是一种可逆换基，配对归一化为

$$
\boxed{\mathcal B_i([x],[y])=[-\varepsilon_i s^{-k_i}\overline x\,y],
\qquad x,y\in R/(s^{k_i}).}
\tag{42.2}
$$

公式明确展示局部配对如何保存每个消失阶的正负符号。但要使某个阶上的正负总量不依赖这种对角化选择，还应当给出只用模与配对本身的读取方法。

## 42.3 扭模按消失次数过滤

为任意 $k\ge0$，定义 $A[k]=\{x\in A_{\omega_0}:s^k x=0\}$，其中 $A[0]=0$。对于 $k\ge1$，取商

$$
W_k=A[k]\big/\big(A[k-1]+s A[k+1]\big).
\tag{42.3}
$$

分母确为 $A[k]$ 的子模，因为 $s A[k+1]\subseteq A[k]$。又 $s A[k]\subseteq A[k-1]$，所以 $s$ 在 $W_k$ 上作用为零，$W_k$ 是有限维复向量空间（系数由 $R/(s)=\mathbb C$ 作用）。它从局部扭模中恰好提取长度等于 $k$ 的循环分量。验证如下：在单个分量 $R/(s^e)$ 中，

$$
A[k]=
\begin{cases}
s^{e-k} R/(s^e),&k<e,\\
R/(s^e),&k\ge e .
\end{cases}
$$

当 $e<k$ 时整个 $A[k]$ 已包含在 $A[k-1]$；当 $e>k$ 时 $s A[k+1]=A[k]$；只有 $e=k$ 才有商为 $R/(s)$ 的一维空间。因此

$$
\dim_{\mathbb C}W_k=\#\{i:k_i=k\}.
\tag{42.4}
$$

这里不能只取 $A[k]/A[k-1]$：那会把长度大于 $k$ 的循环模也留下，不能专门区分消失阶。

## 42.4 剩余形式及其内在正负号

对 $x,y\in A[k]$，定义

$$
\boxed{b_k([x],[y])=\operatorname{coeff}_{s^{-k}}\mathcal B_{\rm loc}(x,y)
=\operatorname{coeff}_{s^{-1}}\bigl(s^{k-1}\mathcal B_{\rm loc}(x,y)\bigr).}
\tag{42.5}
$$

两种描述等价，系数皆取 Laurent 主部中的对应项。因为取解析芽的商不改变负次系数，所以右边关于配对值的代表无关。我们再证明它对 $W_k$ 的代表也无关，以及非退化性。

利用 (42.2) 的正交分量，分三类检查。在长度 $e<k$ 的分量，配对最多有 $e$ 阶极点，$s^{-k}$ 系数为零，其贡献完全消失。在长度 $e>k$ 的分量，$x,y\in A[k]$ 都含因子 $s^{e-k}$，所以配对的最低可能幂次为 $2(e-k)-e=e-2k>-k$，目标系数也零。只有 $e=k$ 的分量成功留下 $-\varepsilon_i\overline{x(0)}y(0)$，只依赖模 $s$ 的值；加上属于 $A[k-1]+sA[k+1]$ 的部分不会影响该值。这证明 (42.5) 良定义，并且是一个普通复 Hermitian 形式。在相应的一维分量上其矩阵恰为 $-\varepsilon_i$，于是非退化，且

$$
\boxed{\operatorname{sign} b_k=-\sum_{k_i=k}\varepsilon_i.}
\tag{42.6}
$$

该公式现在只需从模及分式配对内在构造 $W_k,b_k$ 即可读取，故证明上一章中特定消失阶对应的正负符号数是解析合同不变量（维数和签名同时确定正负指数）。这里 $b_k$ 取值在 $\mathbb C$ 而不是 $K/R$，两种类型的配对不应混同。如果改变局部参数，本文固定 $s$ 增大对应沿单位圆逆时针行走；反向参数会使奇阶的符号反转，所以方向约定也是跳跃数的一部分。

## 42.5 签名跳跃与根处读数的精确恢复

代入上一章 (41.5)，得到

$$
\boxed{\sigma_+-\sigma_-=-2\sum_{\substack{k\ge1\\ k\ {\rm odd}}}\operatorname{sign} b_k,}
\tag{42.7}
$$

以及

$$
\boxed{\sigma_0-\frac{\sigma_-+\sigma_+}{2}
=\sum_{\substack{k\ge1\\ k\ {\rm even}}}\operatorname{sign} b_k.}
\tag{42.8}
$$

所有求和仅涉及有限个非零 $W_k$。这就从 Alexander 模的局部链接配对直接得出重根处的跳：仅知道模分解本身，能知道每个 $k$ 的维数、根重数和零指标，却不能区分这些层里的正负形式。需保留分式链接的符号才足以确定两侧差及根点与平均值的偏离。

例如若局部配对是两个循环分量的直和：$R/(s^2)$ 上生成元自配对 $-s^{-2}$，$R/(s^3)$ 上生成元自配对 $+s^{-3}$。则 $b_2$ 为负一维，$b_3$ 为正一维。依次由 (42.7)、(42.8)，签名差为 $-2$，实际根处比两侧平均低一；模的长度总和为五而零指标二。这与上一章的解析形式 $\operatorname{diag}(1,s^2,-s^3)$ 的局部正阶数据一致。未消失的单位方向影响根处共同背景签名（因此只凭局部扭模无法恢复签名的绝对背景值），但不影响这些差值。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 从 $H=(1-\overline t)M$ 和 $B=(t-1)M^{-1}$ 独立导出 (42.1)，并说明为什么乘 $\rho^{-1/2}$ 可作为每个局部循环模的合法换基，而在原整 Laurent 环未必存在这种换基。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 设局部扭模为 $R/(s)\oplus R/(s^3)\oplus R/(s^3)\oplus R/(s^4)$。求全部非零 $W_k$ 的复维数、根重数和零指标。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 在练习 42.2 中，四个正交循环分量的归一化自配对依次是 $s^{-1},s^{-3},-s^{-3},s^{-4}$ 模解析芽。求所有 $b_k$ 的签名及两侧跳、根处与平均值的差。

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对三叶结在 $\omega_0=e^{i\pi/3}$ 的局部配对，利用上一章实际签名从零变为负二、根重数一的计算，求剩余形式的维数与符号。镜像有何变化？

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 设某个单位圆根处的局部配对只有长度二与长度四的非零循环分量。证明两侧签名必相同；说明这里是否还能仅凭循环分量的长度和个数断言根处签名等于两侧读数。

</div>

[查看本章题解](SOLUTIONS.md#第四十二章)
