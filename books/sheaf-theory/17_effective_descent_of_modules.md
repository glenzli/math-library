# 第十七章　有了重叠上的同构，原来的模能不能造出来

上一章知道从一个 $A$-模出发，换到 $B$ 后如何从相容元素读回原模。现在反过来：手头只有一个 $B$-模，以及它在两份重叠上如何识别的同构。若三重重叠的识别满足余循环，能否证明这个模确实来自 $A$？关键是将重叠同构压缩成一个映射，再直接计算其等化子。

## 17.1　把三重重叠翻译成三个等式

沿用[第十六章](16_faithful_flatness_and_amitsur_exactness.md)的 $A\to B$。令 $N$ 是 $B$-模，两个嵌入 $p_1,p_2:B\to B\otimes_A B$ 分别把 $b$ 送到 $b\otimes1$、$1\otimes b$。沿两者扩标后的 $N$ 可分别写成 $N\otimes_A B$ 与 $B\otimes_A N$；$B\otimes_A B$ 按两个因子分别作用。

**定义 17.1（下降数据）。** 一个下降数据是 $N$ 与一个 $B\otimes_A B$-线性同构
$$
\theta:N\otimes_A B\xrightarrow{\sim}B\otimes_A N .
$$
在 $B^{\otimes_A3}$ 上，用 $\theta_{ij}$ 表示把模从第 $i$ 份移动到第 $j$ 份的相应同构。要求 $\theta_{23}\theta_{12}=\theta_{13}$；沿乘法 $B\otimes_A B\to B$ 拉回到对角线后也要求为恒等。后一个条件通常称为归一条件，它也随同构的余循环得到：把三个因子都移到对角线，所得同构满足自己的平方等于自己，因此只能为恒等。

把 $\theta$ 的作用只记在 $n\otimes1$ 上，得到 $A$-线性映射
$$
\rho:N\longrightarrow B\otimes_A N,\qquad
\rho(n)=\theta(n\otimes1).
$$
同构的线性和两项相容性等价于以下三个可直接使用的条件：
$$
\begin{aligned}
\rho(bn)&=(b\otimes1)\rho(n),\\
\mu\rho(n)&=n,\qquad \mu(b\otimes n)=bn,\\
(1\otimes\rho)\rho(n)&=\sum_i b_i\otimes1\otimes n_i
\quad\text{若 }\rho(n)=\sum_i b_i\otimes n_i .
\end{aligned}
\tag{17.1}
$$
第一式来自第一因子 $B$ 的作用，第二式是沿对角线合并两份 $B$。第三式来自 $\theta_{23}\theta_{12}=\theta_{13}$：对 $n\otimes1\otimes1$，前一路依次对 $n$、$n_i$ 应用 $\rho$，后一路只对 $n$ 应用一次，并将中间因子留为 $1$。写成纯张量和只是便于计算，右边是插入单位元的 $A$-线性映射作用在 $\rho(n)$ 上，故不依赖表示。

反过来，给满足 (17.1) 的 $\rho$，可由
$$
\theta(n\otimes b)=\sum_i b_i\otimes b n_i,\qquad
\theta^{-1}(b\otimes n)=\sum_i b n_i\otimes b_i
\tag{17.2}
$$
恢复下降数据。第一式由第一条条件保证 $B\otimes_A B$-线性；两式都尊重 $A$-张量关系。若 $\rho(n_i)=\sum_j b_{ij}\otimes n_{ij}$，第三式是
$\sum_{i,j}b_i\otimes b_{ij}\otimes n_{ij}=\sum_i b_i\otimes1\otimes n_i$。
将它分别经 $a\otimes c\otimes m\mapsto am\otimes bc$ 与 $a\otimes c\otimes m\mapsto bc\otimes am$，即可把 (17.2) 的两种复合化为恒等；最后都用到 $\sum_i b_i n_i=n$。归一和余循环也由 (17.1) 在各生成元上核对。这样以后可以用 $\rho$ 或重叠同构来描述同一份数据。

## 17.2　忠实平坦保证有效下降

**定理 17.2。** 若 $A\to B$ 忠实平坦，任意模的下降数据都来自一个 $A$-模。具体地，令
$$
M=\{n\in N:\rho(n)=1\otimes n\}.
\tag{17.3}
$$
则 $\Phi:B\otimes_A M\to N,\ b\otimes m\mapsto bm$ 为同构，且它把扩张来的标准下降数据送成原数据。这个构造给出 $A$-模与 $B$ 上下降数据范畴的等价。

**证明。** 记 $\eta(n)=1\otimes n$。因 $B$ 平坦，将 (17.3) 这个等化子再张量 $B$ 后，$B\otimes_A M$ 就可视为 $B\otimes_A N$ 内的子模
$$
E=\{u:(1\otimes\rho)(u)=(1\otimes\eta)(u)\}.
$$
这是用平坦性保持 $\rho-\eta$ 的核，完全不要求这个核有限生成。由 (17.1) 的第三式，$\rho(n)$ 总落在 $E$ 内；其经 $\mu$ 的复合为恒等。若反过来 $u=\sum b_i\otimes n_i\in E$，则
$$
\rho\mu(u)=\sum_i (b_i\otimes1)\rho(n_i).
$$
它等于把等式 $(1\otimes\rho)u=(1\otimes\eta)u$ 的头两个 $B$ 因子相乘后的结果，右边恰给 $u$。因此 $\rho$ 与 $\mu|_E$ 互为逆，而 $\mu|_E$ 就是 $\Phi$。

扩张模 $B\otimes_A M$ 的标准映射为 $b\otimes m\mapsto b\otimes(1\otimes m)$。对 $m$ 满足 (17.3) 时，由 (17.1) 第一式 $\rho(bm)=b\otimes m$，这说明 $\Phi$ 尊重下降数据。

还需证明从原 $A$-模出发再下降，确实得到原模。若 $N=B\otimes_A M_0$ 带标准数据，则 (17.3) 正是第十六章比较两次插入 $1$ 的等化子。忠实平坦下的 Amitsur 正合性给 $M_0$ 与此等化子的自然同构。因此两种构造在对象上互为逆。一个 $B$-模同态若与 $\rho$ 交换，就限制为等化子之间的 $A$-模同态；反过来扩标这些限制，在 $\Phi$ 的同构下回到原同态。于是确实得到范畴等价。

注意两个环节的分工：$B$ 平坦使我们能在扩标后保住核；忠实使从已有 $A$-模出发的两次操作不会丢掉信息。当扩张为 $\mathbb Z\to\mathbb Q$ 时，前一环节仍能做，但不同的扭结模都会扩成零，当然不能得到这样的等价。

## 17.3　一个确实带有非平凡识别的例子

设 $A=\mathbb R$、$B=\mathbb C$，$N$ 为复向量空间。给定半线性对合 $\tau$，即 $\tau(z n)=\bar z\,\tau(n)$ 和 $\tau^2=\operatorname{id}$。对每个 $n$ 写
$$
n_+=\frac{n+\tau(n)}2,\qquad n_-=\frac{n-\tau(n)}{2i},\qquad
n=n_++i n_- .
$$
两个分量都被 $\tau$ 固定。令 $\rho(n)=1\otimes n_++i\otimes n_-$。由于乘 $i$ 会把这两个分量变成 $-n_-,n_+$，$\rho$ 满足 (17.1) 中的 $B$-线性条件；乘法当然将这两项还原为 $n$。而固定向量 $m$ 满足 $\rho(m)=1\otimes m$，于是插入单位的余循环也成立。这给出一份下降数据，(17.3) 恰捡出实子空间 $N^\tau$：用 $1,i$ 作为第一张量因子的实基时，要求 $i$ 的系数 $n_-$ 消失。

例如 $N=\mathbb C$ 且 $\tau(z)=-\bar z$，则 $N^\tau=i\mathbb R$。虽然原复模只是熟悉的 $\mathbb C$，识别数据换了，下降模在 $N$ 中的落点也换了。要下降的对象一直是“模加其重叠数据”，不是不带识别的模。

对照资料：[The Stacks Project：Effective descent for modules along faithfully flat ring maps](https://stacks.math.columbia.edu/tag/023N)。本章建立了仿射的模下降；要把这一步扩到一般概形上的拟凝聚层，还需用其仿射局部性粘合，不将两者直接等同。

## 习题

[查看本章题解](SOLUTIONS.md#第十七章)

<div data-mb-exercise="ch17-ex01">

**练习 17.1。** 对 $A$-模 $M_0$，写出 $N=B\otimes_A M_0$ 的标准 $\rho$，逐条核对 (17.1)，并指出 (17.3) 在忠实平坦下怎样用上一章算出。

</div>

<div data-mb-exercise="ch17-ex02">

**练习 17.2。** 取对角扩张 $A\to A\times A$。令 $N=N_0\times N_1$，两份交叉识别由一个 $A$-线性同构 $\varphi:N_0\to N_1$ 及其逆给出。直接用匹配条件求下降模，并说明它扩标后如何回到 $N$。

</div>

<div data-mb-exercise="ch17-ex03">

**练习 17.3。** 对 $N=\mathbb C$ 与 $\tau(z)=-\bar z$，求 $\rho(1)$、$\rho(i)$ 及 $\rho(2+3i)$。说明为何只有纯虚数满足 (17.3)。

</div>

<div data-mb-exercise="ch17-ex04">

**练习 17.4。** 若 $A\to B$ 忠实平坦、$I\subseteq A$ 为理想，证明 $IB\cap A=I$（这里交指在 $A\to B$ 下取逆像）。说明这个结论在只平坦时为何可能失败。

</div>

<div data-mb-exercise="ch17-ex05">

**练习 17.5。** 在 $\mathbb Q\to\mathbb Q\times\mathbb Q$ 上，取两份 $N_0=N_1=\mathbb Q$，令对角识别都是恒等，但两个相反方向的识别都乘二。虽各个识别都是同构，为什么这不是下降数据？若硬取所有匹配的对，它们组成什么模？

</div>
