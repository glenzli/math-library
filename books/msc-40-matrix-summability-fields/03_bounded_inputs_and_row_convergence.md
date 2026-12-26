# 第三章　为什么不能让全部有界序列都有求和值

算术平均总是有界的，只要输入有界。但输入若由不断变长的正号段和负号段组成，新一段最终会压过所有较早的项，平均值还是会振荡。这个现象不只是算术平均的缺陷。对一般行绝对可和的矩阵，想让所有有界输入都得到一个极限，必须使各行在绝对值总量的意义下收敛。证明的要点是用一个有界输入同时读取很多彼此错开的行尾。

## 3.1 固定列测试漏掉了什么

记 $\ell^\infty=\{x=(x_k)_{k\ge0}:\sup_k|x_k|<\infty\}$，$\ell^1=\{a=(a_k)_{k\ge0}:\sum_k|a_k|<\infty\}$，分别用一致范数和绝对值和赋范。$\ell^\infty$ 完备：一致范数的 Cauchy 列逐坐标收敛，且其共同有界性给出一个有界极限；将坐标极限代入一致 Cauchy 界，得到一致收敛。

设 $A$ 的每一行 $a_n=(a_{nk})_{k\ge0}$ 都属于 $\ell^1$，不要求三角形状。对有界实数列 $x$，第 $n$ 个输出
$$
(Ax)_n=\langle a_n,x\rangle=\sum_{k\ge0}a_{nk}x_k
$$
绝对收敛，且 $|\langle a_n,x\rangle|\le\|a_n\|_1\|x\|_\infty$。取 $x_k=\operatorname{sgn}(a_{nk})$ 可以达到这一上界，所以该行泛函在 $\ell^\infty$ 上的范数正好是 $\|a_n\|_1$。

例如算术平均的第 $n$ 行在 $0,\ldots,n$ 上均取 $1/(n+1)$，其他位置为零。任一固定列趋于零，而每行范数仍为一。因而只用单位坐标输入测试，无法看见系数分散到越来越远的全部质量。

## 3.2 用一个输入交替读出不消失的质量

<a id="all-bounded-inputs-row-l1-test"></a>

**定理 3.1（有界输入的收敛判据）。** 对上述实矩阵，以下两件事等价：

1. 对每个 $x\in\ell^\infty$，$Ax$ 是收敛数列；
2. 存在 $a\in\ell^1$，使 $\|a_n-a\|_1\to0$。

如果成立，$a_k=\lim_n a_{nk}$ 对每个 $k$ 成立，且所有有界输入的求和值都是 $\langle a,x\rangle$。输出与该值之差在 $\ell^\infty$ 的单位球上一致趋零。

**证明。** 第二项推出第一项，因为 $|\langle a_n-a,x\rangle|\le\|a_n-a\|_1\|x\|_\infty$，并同时给出极限公式和一致性。逐项收敛也由同一范数界得到。

反过来，设第一项成立。用 $e_k$ 测试得到固定列的极限 $a_k$。由 $\ell^\infty$ 完备及[一致有界原理](https://github.com/glenzli/math-library/blob/main/books/functional-analysis/07_baire_category_and_uniform_boundedness.md)，各行泛函的范数一致有界，记上界为 $M$。每个有限的 $\sum_{k=0}^K |a_k|$ 可以逐项取极限，故小于等于 $M$，所以 $a\in\ell^1$。写 $b_n=a_n-a$，则 $b_{nk}\to0$ 对固定 $k$ 成立，且对每个有界 $x$，$\langle b_n,x\rangle$ 都是 Cauchy 列。

若 $\|b_n\|_1$ 不趋零，存在 $\delta>0$ 和任意大的 $n$ 使 $\|b_n\|_1\ge\delta$。从 $m_0=-1$ 开始，依次选严格递增的 $n_j$ 和严格递增的 $m_j$。选 $n_j$ 使 $\|b_{n_j}\|_1\ge\delta$，且 $\sum_{k\le m_{j-1}}|b_{n_j,k}|<\delta/8$；前缀是有限的，所以可由固定列趋零满足后一个要求。再用该行绝对可和选 $m_j$ 使 $\sum_{k>m_j}|b_{n_j,k}|<\delta/8$。块 $m_{j-1}<k\le m_j$ 至少含有 $3\delta/4$ 的绝对值质量。

在第 $j$ 块定义 $x_k=(-1)^j\operatorname{sgn}(b_{n_j,k})$，所以 $\|x\|_\infty\le1$，而第 $n_j$ 行的块外贡献绝对值不足 $\delta/4$。于是
$$
(-1)^j\langle b_{n_j},x\rangle>\delta/2
$$
对所有 $j$ 成立。奇偶两列的读数之间始终有正间隔，与同一 $x$ 的读数应为 Cauchy 矛盾。这证明 $\|b_n\|_1\to0$。$\square$

这个选块论证用到的是固定列趋零和逐行绝对可和：前者把每次选中的质量移到已用前缀之后，后者让它在新的有限末端以前留下足够多的质量。一旦这些质量不消失，单个符号列便足以区分奇偶两组选中的行。

## 3.3 正则方法的共同边界

<a id="regular-methods-miss-bounded-inputs"></a>

**推论 3.2（正则矩阵一定遗漏某些有界输入）。** 设 $A$ 各行属于 $\ell^1$ 且对所有通常收敛实数列正则，即其输出趋于输入的通常极限。则至少存在一个有界实数列 $x$，使 $Ax$ 不收敛。

**证明。** 因为 $e_k$ 通常收敛于零，固定列极限全为零。如果所有有界输入都有极限，定理 3.1 便给出 $\|a_n\|_1\to0$；但常值输入 $\mathbf1$ 的读数即行和，依正则性必须趋于一。这里 $|\sum_k a_{nk}|\le\|a_n\|_1$ 直接给出矛盾。$\square$

对算术平均，可以不使用一般的选块构造。让第 $j$ 块长度为 $L_j=2^{2^j}$，块内的值恒为 $(-1)^j$，块从 $j=0$ 起相继拼接。设第 $j$ 块以前的项数为 $P_j$，该块末的平均值距 $(-1)^j$ 至多为 $2P_j/(P_j+L_j)$。而 $P_j\le j\,2^{2^{j-1}}$ 对 $j\ge1$ 成立，故该误差趋零。于是在两种奇偶块末，平均值分别趋于 $1$ 与 $-1$。输入只取两个值，失败不是由无界增长造成的。

## 习题

<div data-mb-exercise="mf-03-mixture-outside">

**3.1** 对 $n\ge1$，令 $a_n=(1-\varepsilon_n)e_0+\varepsilon_n e_n$，其中 $0\le\varepsilon_n\le1$；取 $a_0=e_0$。分别给出该矩阵对全部有界输入收敛的充要条件和正则的充要条件，解释两者不能同时成立。

</div>

<div data-mb-exercise="mf-03-signed-two-point">

**3.2** 令 $a_n=(e_{2n}-e_{2n+1})/2$。证明它在每个收敛输入上求值为零，再直接构造取值在 $\{-1,1\}$ 内的输入使输出不收敛。

</div>

<div data-mb-exercise="mf-03-nonnegative-mass">

**3.3** 设 $a_n,a\in\ell^1$ 都逐项非负，且 $a_{nk}\to a_k$ 对每个 $k$ 成立。证明 $\|a_n-a\|_1\to0$ 当且仅当各行的质量 $\sum_k a_{nk}$ 趋于 $\sum_k a_k$。指出为什么绝对值和的证明不能仅用带符号行和。

</div>

<div data-mb-exercise="mf-03-uniform-error-sharp">

**3.4** 对算术平均 $\sigma_n(x)$，计算 $\sup\{|\sigma_n(x)-\lim_kx_k|:x\in c,\ \|x\|_\infty\le1\}$。它与每个固定 $x\in c$ 的误差趋零是否矛盾？

</div>

<div data-mb-exercise="mf-03-positive-subsequences">

**3.5** 设每行 $a_n$ 都是非负、质量为一的有限支撑序列，且对每个固定 $k$ 有 $a_{nk}\to0$。构造一个仅取 $0,1$ 的输入，使其输出沿某个子序列趋一、沿另一子序列趋零。选取有限块时允许各次误差门槛不同。

</div>
