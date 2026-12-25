# 第三百三十一章　Frobenius 特征映射与诱导乘法：为什么对称函数的幂和内积恰是对称群类函数的内积？

Schur 函数的 Hall 内积与 Murnaghan–Nakayama 边带系数已经在前面建立。要把这些系数真正识别为对称群的特征标，需要说明各个循环型怎样进入对称函数环，以及诱导表示怎样转化为普通的函数乘积。Frobenius 特征映射恰提供这个联系。本章从对称群的共轭类计数和诱导表示的陪集迹公式出发，证明该映射保持内积与诱导乘积，并直接计算平凡表示、符号表示和置换表示的像。

## 331.1 循环型与共轭类大小

记 $S_n$ 为 $n$ 个标号元素的全排列群。每个排列可唯一分解成两两不交的循环（不计循环排列的先后，并把长度为一的不动点也列入），其循环长度降序排列成一个 $n$ 的划分 $\nu=(\nu_1,\ldots,\nu_\ell)$，称为循环型。

两个排列共轭当且仅当循环型相同。确实，共轭相当于对所有元素重新标号，必保持循环长度；而对于同循环型排列，可逐个将相同长度循环的对应位置重新标号，得到实现共轭的一个排列。因此复值类函数（在共轭类内取常值的函数）由对每个划分 $\nu\vdash n$ 的取值完全确定。

按照[第 327 章](327_hall_inner_product_and_skew_schur_functions.md)的记号，设每个长度 $j$ 的部件数为 $m_j(\nu)$，令
$$
 z_\nu=\prod_j j^{m_j(\nu)}m_j(\nu)!.
$$

**命题。** 循环型 $\nu$ 的排列共有 $n!/z_\nu$ 个。

**证明。** 将 $n$ 个标签按任意顺序排成一列，分割成长度 $\nu_1,\ldots,\nu_\ell$ 的连续块，各块按其内部次序读为一个循环。共有 $n!$ 种列排序。每个长度为 $j$ 的循环可以选择任一格作起始位置而不改变循环，因而产生 $j$ 份重复；另外相同长度 $j$ 的 $m_j(\nu)$ 个循环块之间可任意换位，又产生 $m_j(\nu)!$ 份重复。不同长度块的位置已固定，不再重复。故每个得到的排列均被重复恰 $\prod_j j^{m_j}m_j!=z_\nu$ 次，所求数量为其商。证毕。

## 331.2 Frobenius 特征映射是等距线性同构

记 $\operatorname{Cl}(S_n)$ 为复值类函数空间，采用标准内积（第一个变量线性）
$$
 \langle f,g\rangle_{S_n}=\frac1{n!}\sum_{\pi\in S_n}
           f(\pi)\overline{g(\pi)}.
$$
用循环型分组，得到
$$
 \langle f,g\rangle_{S_n}
 =\sum_{\nu\vdash n}\frac{f(\nu)\overline{g(\nu)}}{z_\nu}.
 \tag{331.1}
$$
这里 $f(\nu)$ 表示在循环型 $\nu$ 上的值。

将稳定对称函数环的有理系数扩成复数，并把 Hall 双线性型相应扩成 Hermitian 型（仍约定第一变量线性），幂和基满足 $\langle p_\nu,p_\eta\rangle=\delta_{\nu\eta}z_\nu$。定义次数 $n$ 的 Frobenius 特征映射
$$
 \operatorname{ch}_n(f)=
 \sum_{\nu\vdash n}\frac{f(\nu)}{z_\nu}p_\nu.
 \tag{331.2}
$$

**定理。** 它是从类函数空间到次数 $n$ 的对称函数空间的等距线性同构。

**证明。** 类函数可任意指定各循环型上的值；幂和函数 $p_\nu$ 给对称函数基，且 $z_\nu$ 非零，所以式 (331.2) 恰把一组坐标作非零缩放，给可逆线性映射。再用 Hall 内积，得到
$$
 \begin{aligned}
 \langle\operatorname{ch}_n(f),\operatorname{ch}_n(g)\rangle
 &=\sum_{\nu\vdash n}
   \frac{f(\nu)\overline{g(\nu)}}{z_\nu^2}z_\nu\\
 &=\langle f,g\rangle_{S_n},
 \end{aligned}
$$
最后用式 (331.1)。证毕。

对 $n=0$ 约定 $S_0$ 为平凡群，唯一循环型为空划分，$z_\varnothing=1$，特征映射的像为常数。特别地，恒等元素的循环型为 $(1^n)$；因此任一类函数还满足
$$
 \langle\operatorname{ch}_n(f),p_1^n\rangle=f(\operatorname{id}).
 \tag{331.3}
$$
对于特征标，右侧恰为表示的维数，为后面识别不可约表示提供一个符号检验。

## 331.3 诱导表示与稳定子集

设 $a,b\ge0$，$a+b=n$。子群 $S_a\times S_b\subseteq S_n$ 是保持一个指定 $a$ 元标签子集及其补集的全部排列。设 $f,g$ 分别为 $S_a,S_b$ 的有限维复表示的特征标，外张量积表示的特征标在子群中为 $f(\pi_A)g(\pi_B)$。考虑将这个表示诱导到 $S_n$，其特征标记为 $f*g$。

简要说明诱导表示的迹计算机制。对一般有限群 $G$ 的子群 $H$，若 $W$ 为 $H$ 的表示，诱导表示可写成 $\mathbb C[G]\otimes_{\mathbb C[H]}W$。选一组左陪集代表，底层向量空间是各陪集所对应的 $W$ 拷贝的直和。任一 $g\in G$ 会按左乘的陪集置换把一个拷贝送到另一个拷贝。若某陪集不是不动点，则其对应的对角块为零，在整个矩阵迹中没有贡献；若陪集 $xH$ 被保持，则 $gx=xh$ 对某 $h\in H$ 成立，该对角块的迹是 $W(h)$ 的迹。

对 $G=S_n,H=S_a\times S_b$，每个左陪集由指定 $a$ 元子集的像唯一决定。故被某排列 $\pi$ 固定的陪集恰是满足 $\pi(A)=A$ 的 $a$ 元子集 $A$，即由循环型中的若干完整循环组成的子集。对应的补集为 $B$。于是
$$
 (f*g)(\pi)=
 \sum_{\substack{A\subseteq\{1,\ldots,n\}\\ |A|=a,\ \pi(A)=A}}
 f(\pi|_A)g(\pi|_B).
 \tag{331.4}
$$
这里把 $\pi|_A,\pi|_B$ 通过任意标号分别识别为 $S_a,S_b$ 中的排列；由于特征标为类函数，选择不影响结果。

固定循环型 $\nu$，若 $A$ 上的循环型为 $\lambda$、补集上的是 $\mu$，则 $\nu$ 的部件多重集恰为 $\lambda$ 与 $\mu$ 的并（计重数），并且
$$
 \#A\text{ 具有这一分拆}=
 \prod_{j\ge1}\binom{m_j(\nu)}{m_j(\lambda)}
 =\frac{z_\nu}{z_\lambda z_\mu}.
 \tag{331.5}
$$
最后一个等号中相同长度的幂因子彼此约掉，只剩二项系数的阶乘比。

## 331.4 诱导变成对称函数乘法

**定理。** 对上述两个特征标及其诱导乘积，
$$
 \operatorname{ch}_n(f*g)
 =\operatorname{ch}_a(f)\operatorname{ch}_b(g).
 \tag{331.6}
$$

**证明。** 将式 (331.4) 按限制循环型分组，并使用式 (331.5)，得到
$$
 (f*g)(\nu)
 =\sum_{\substack{\lambda\vdash a,\ \mu\vdash b\\
                   \lambda\sqcup\mu=\nu}}
       \frac{z_\nu}{z_\lambda z_\mu}f(\lambda)g(\mu).
$$
这里 $\lambda\sqcup\mu$ 表示划分部件多重集的并。用它代入特征映射公式，并交换有限求和次序，得到
$$
 \begin{aligned}
 \operatorname{ch}_n(f*g)
 &=\sum_{\lambda\vdash a,\mu\vdash b}
       \frac{f(\lambda)g(\mu)}{z_\lambda z_\mu}p_{\lambda\sqcup\mu}\\
 &=\left(\sum_{\lambda\vdash a}\frac{f(\lambda)}{z_\lambda}p_\lambda\right)
   \left(\sum_{\mu\vdash b}\frac{g(\mu)}{z_\mu}p_\mu\right),
 \end{aligned}
$$
因为 $p_{\lambda\sqcup\mu}=p_\lambda p_\mu$。这就是式 (331.6)。证毕。

对特征标的整数线性组合（虚特征标）也可将诱导乘积双线性延拓，故同样保持式 (331.6)。要强调，这里的乘积来自不同对称群表示的外张量积之后再诱导到更大对称群，并不是同一个群两表示直接张量积的特征标逐点乘法。后者对应另一种对称函数乘法，不能与这里的普通乘积混淆。

## 331.5 平凡、符号及置换表示的像

记 $\mathbf 1_n$ 为 $S_n$ 的平凡特征标，其对每个循环型取值一。按照式 (331.2)，
$$
 \sum_{n\ge0}\operatorname{ch}_n(\mathbf1_n)t^n
 =\sum_\nu\frac{p_\nu}{z_\nu}t^{|\nu|}
 =\exp\left(\sum_{k\ge1}\frac{p_k t^k}{k}\right)
 =\prod_i(1-x_it)^{-1}.
$$
最后一项是完全齐次对称函数的生成函数，故
$$
 \operatorname{ch}_n(\mathbf1_n)=h_n=s_{(n)}.
 \tag{331.7}
$$

符号特征标 $\operatorname{sgn}_n$ 在循环型 $\nu$ 上取值 $(-1)^{n-\ell(\nu)}$，因为长度为 $j$ 的循环可分解为 $j-1$ 个换位。因此同样利用指数级数，
$$
 \sum_{n\ge0}\operatorname{ch}_n(\operatorname{sgn}_n)t^n
 =\exp\left(\sum_{k\ge1}\frac{(-1)^{k-1}p_k t^k}{k}\right)
 =\prod_i(1+x_it).
$$
右侧是初等对称函数生成函数，故
$$
 \operatorname{ch}_n(\operatorname{sgn}_n)=e_n=s_{(1^n)}.
 \tag{331.8}
$$

对任一划分 $\lambda=(\lambda_1,\ldots,\lambda_r)$，其 Young 子群为保持每个指定大小为 $\lambda_i$ 的标签块的排列群 $S_{\lambda_1}\times\cdots\times S_{\lambda_r}$。在该子群上取平凡表示后诱导到 $S_n$，得到自然的陪集置换表示 $M^\lambda$。由式 (331.6) 的重复使用，有
$$
 \operatorname{ch}_n(M^\lambda)=h_{\lambda_1}\cdots h_{\lambda_r}=h_\lambda.
 \tag{331.9}
$$
这里沿逐步合并标签块进行诱导；诱导的传递性可以直接由群代数张量积同构
$$
 \mathbb C[G]\otimes_{\mathbb C[K]}
  (\mathbb C[K]\otimes_{\mathbb C[H]}W)
 \cong\mathbb C[G]\otimes_{\mathbb C[H]}W
$$
核对，其中 $H\le K\le G$。

例如 $n=3$ 时，从 $S_2\times S_1$ 的平凡表示诱导到 $S_3$ 就是三点上的置换表示。其在排列 $\pi$ 上的迹为不动点数，因此三个循环型 $(1^3),(2,1),(3)$ 上的取值依次为三、一、零。特征映射给 $p_1^3/2+p_2p_1/2=h_2h_1$，和式 (331.9) 一致。

下一章将使用任意 $h_\lambda$ 都来自真正置换表示这一事实，以及 Schur 函数的 Jacobi–Trudi 行列式和正交归一性，构造并识别全部对称群不可约特征标。

## 习题

<div data-mb-exercise="ch331-ex01">

列出 $S_4$ 的全部循环型，分别计算 $z_\nu$ 与相应共轭类大小，并核对类大小之和为二十四。

</div>

<div data-mb-exercise="ch331-ex02">

直接使用式 (331.2) 计算 $S_3$ 的平凡特征标与符号特征标的像，并分别核对它们是 $h_3$ 与 $e_3$。

</div>

<div data-mb-exercise="ch331-ex03">

对于 $S_2\times S_1$ 的平凡表示诱导到 $S_3$，用稳定子集公式 (331.4) 计算三个循环型上的值，并核对其特征映射等于 $h_2h_1$。

</div>

<div data-mb-exercise="ch331-ex04">

令 $f$ 为 $S_2$ 的符号特征标，$g$ 为另一个 $S_2$ 的平凡特征标。用式 (331.4) 计算 $f*g$ 在 $S_4$ 的各个循环型上的值，再求其特征映射与 $e_2h_2$ 比较。

</div>

<div data-mb-exercise="ch331-ex05">

设 $\rho$ 为 $S_n$ 的左正则表示的特征标。说明它在恒等元素及其他元素处的值，并求 $\operatorname{ch}_n(\rho)$。用式 (331.3) 核对其维数。

</div>
