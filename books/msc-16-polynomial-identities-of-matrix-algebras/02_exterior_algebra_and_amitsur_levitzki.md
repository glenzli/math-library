# 第二章　用外代数证明 Amitsur–Levitzki 恒等式

为了从一堆矩阵积里取出交错排列的和，我们给第 $i$ 个矩阵附上一个辅助字母 $e_i$。交换两个辅助字母会产生一个负号，而重复使用一个字母会让该项为零。于是一个矩阵的高次幂就能同时记录所有排列。接下来要证明这个高次幂为零，关键在于平方以后的矩阵元可以交换，进而能使用通常的 Cayley–Hamilton 定理。

## 2.1 奇次元素的交换会变号

令 $E$ 为 $\mathbb Q$ 上由 $e_1,\ldots,e_N$ 生成的外代数。它以 $1$ 及
$$
e_{i_1}\cdots e_{i_k},\qquad 1\le i_1<\cdots<i_k\le N,
$$
为基。乘两个基元时，若指标集合相交，积规定为零。若互不相交，把拼接后的指标排序，乘上排序置换的符号。无重复时，连乘的符号由整个拼接串的置换决定，所以不依赖括号。若整个串有重复，任一括号下最终都为零。因而这些规则给出一个结合代数。

由定义，$e_i^2=0$，且 $e_i e_j=-e_j e_i$。一个齐次基词的次数是其字母个数。若 $a,b$ 分别是次数 $r,s$ 的齐次元素，把两个基词的顺序交换需要 $rs$ 次交换，故有
$$
ab=(-1)^{rs}ba.
\tag{2.1}
$$
重复指标时两边都为零，线性延拓得到一般齐次元素的等式。于是偶数次的直和 $E^{\mathrm{ev}}$ 是含幺交换子代数，并且每个偶次元素与全代数交换。

## 2.2 为什么偶次幂的迹消失

**引理 2.1（奇次矩阵的偶次迹）。** 若 $X$ 是 $n\times n$ 矩阵，每项是 $E$ 的一次元素，则对任何 $j\ge1$，$\operatorname{tr}(X^{2j})=0$。

**证明。** 迹是以 $i_0,i_1,\ldots,i_{2j-1}$ 为指标的和，每项为
$$
x_{i_0 i_1}x_{i_1i_2}\cdots x_{i_{2j-1}i_0}.
$$
将所有指标循环平移一位，是迹求和指标集的一个双射，得到同一个和。对应的项正好把首因子移到末尾，它与其他 $2j-1$ 个一次元素交换，由式 (2.1) 乘上 $(-1)^{2j-1}=-1$。于是迹等于其相反数。由于以 $\mathbb Q$ 为底，乘 $2$ 可逆，迹为零。$\square$

特别地，令 $B=X^2$。其矩阵元都是偶次，属于交换子代数 $E^{\mathrm{ev}}$，且 $\operatorname{tr}(B^j)=0$。

**引理 2.2（从迹读出特征多项式）。** 设 $C$ 为含幺交换 $\mathbb Q$-代数，$B\in M_n(C)$。若 $\operatorname{tr}(B^j)=0$ 对每个 $j\ge1$，则 $\det(\lambda I-B)=\lambda^n$，且 $B^n=0$。

**证明。** 写 $D(t)=\det(I-tB)$，其常数为 $1$。在形式幂级数环中，$I-tB$ 的逆是 $\sum_{m\ge0}t^m B^m$。行列式逐项求导，以一个矩阵元为变量时所得系数就是它的余子式，因此
$$
D'(t)=-\operatorname{tr}\big(\operatorname{adj}(I-tB)B\big)
=-D(t)\sum_{m\ge0}t^m\operatorname{tr}(B^{m+1}).
\tag{2.2}
$$
第二个等号使用伴随矩阵恒等式 $\operatorname{adj}(I-tB)=D(t)(I-tB)^{-1}$。由假设 $D'(t)=0$，且 $C$ 中每个正整数可逆，故 $D(t)=1$。按系数换成 $\det(\lambda I-B)=\lambda^nD(1/\lambda)$，得到特征多项式为 $\lambda^n$。Cayley–Hamilton 定理给出 $B^n=0$。$\square$

Cayley–Hamilton 在这里可用于含幂零元素的交换代数。其通常的伴随矩阵证明只依赖交换性。具体地，把 $\operatorname{adj}(\lambda I-B)=\sum_k C_k\lambda^k$ 代入 $\operatorname{adj}(\lambda I-B)(\lambda I-B)=\det(\lambda I-B)I$，逐项把右侧的形式幂 $\lambda^k$ 读成 $B^k$。在左侧，每个 $C_k B^{k+1}$ 都与 $-C_k B B^k$ 相消，右侧便给出特征多项式在 $B$ 处为零。

## 2.3 取最高次系数，再移到任意交换环

**定理 2.3（Amitsur–Levitzki 恒等式）。** 对任意非零含幺交换环 $R$ 和任何 $A_1,\ldots,A_{2n}\in M_n(R)$，
$$
s_{2n}(A_1,\ldots,A_{2n})=0.
\tag{2.3}
$$

**证明。** 先取 $R=\mathbb Q$，外代数取 $N=2n$，置 $X=\sum_{i=1}^{2n}A_i e_i$。其矩阵元都是一次。由引理 2.1，$B=X^2$ 在 $E^{\mathrm{ev}}$ 上满足引理 2.2 的迹假设。因此 $X^{2n}=B^n=0$。

展开 $X^{2n}$。若一个指标用了两次，外代数的积为零。其余项恰由排列 $\pi\in S_{2n}$ 给出，而且 $e_{\pi(1)}\cdots e_{\pi(2n)}=\operatorname{sgn}(\pi)e_1\cdots e_{2n}$。逐格比较外代数基元 $e_1\cdots e_{2n}$ 的系数，得到该系数矩阵 $s_{2n}(A_1,\ldots,A_{2n})=0$。

到一般 $R$ 时，先把各个 $A_i$ 取成矩阵单位。对应的标准多项式值本来是一个整数矩阵，且在 $\mathbb Q$ 上为零，故整数矩阵为零。经 $\mathbb Z\to R$ 映射后，任何矩阵单位的这项代入仍为零。每个 $A_i$ 是 $R$ 系数的矩阵单位线性组合，而 $s_{2n}$ 分别在每个参数上 $R$-线性，所以对所有 $A_i$ 成立。$\square$

证明在有理数上用到了除以正整数。最后一步只运送已经求为零的整数矩阵，因此式 (2.3) 也适用于小特征的底环。

## 习题

<div data-mb-exercise="pi-02-exterior-products">

**练习 2.1。** 在三个外代数字母上令 $\alpha=e_1+e_2,\ \beta=e_2+e_3$。分别计算 $\alpha\beta$、$\beta\alpha$，并直接核对 $(e_1e_2)e_3=e_3(e_1e_2)$。

</div>

<div data-mb-exercise="pi-02-odd-matrix">

**练习 2.2。** 令 $X=\left(\begin{smallmatrix}0&e_1\\e_2&0\end{smallmatrix}\right)$。计算 $X^2$、$\operatorname{tr}(X^2)$ 与 $X^4$，给出每一步使用的外代数关系。

</div>

<div data-mb-exercise="pi-02-two-traces">

**练习 2.3。** 设 $B$ 是任意二阶矩阵，底环为交换 $\mathbb Q$-代数，记 $p_i=\operatorname{tr}(B^i)$。从式 (2.2) 比较到一次项，得到用 $p_1,p_2$ 表示 $\det B$ 的公式。

</div>

<div data-mb-exercise="pi-02-four-units">

**练习 2.4。** 令 $(A_1,A_2,A_3,A_4)=(E_{11},E_{12},E_{21},E_{22})$。直接计算 $s_4(A_1,A_2,A_3,A_4)$。只列出积非零的排列，说明其余为什么为零。

</div>

<div data-mb-exercise="pi-02-small-characteristic">

**练习 2.5。** 在 $M_2(\mathbb F_2)$ 取 $B=I_2$。验证所有 $\operatorname{tr}(B^j)$ 都为零，而 $B^2\ne0$。指出引理 2.2 的哪一步在此不可用，以及定理 2.3 如何避开这一问题。

</div>
