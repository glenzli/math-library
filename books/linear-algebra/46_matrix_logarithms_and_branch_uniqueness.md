# 第四十六章　矩阵对数：幂零尾项、指数分支与唯一性

矩阵指数永远可逆，因此可以问每一个可逆矩阵是否都能由某个矩阵取指数得到。复数域上的答案是肯定的，但对数并不唯一，而实矩阵的实对数甚至可能不存在。上一章已说明 Jordan 块上的指数等于标量指数乘一个有限幂零多项式。本章将这个有限多项式过程反向，证明复可逆矩阵总有对数；接着在明确的谱分支条件下证明主对数的唯一性。最后分别研究实对数的一些严格存在与不存在条件，并解释为何正定 Hermitian 矩阵的 Hermitian 对数特别简单。

## 46.1 幂零代数中的指数与对数互逆

固定 $\mathbb F=\mathbb R$ 或 $\mathbb C$。若矩阵 $N$ 幂零且 $N^\ell=0$，定义有限多项式
$$
\log(I+N)=\sum_{k=1}^{\ell-1}\frac{(-1)^{k+1}}k N^k .
$$
这个和仍幂零，因为它是 $N$ 乘另一个与 $N$ 交换的多项式。因此其矩阵指数也只是有限和。

**引理 46.1（有限幂零互逆公式）。** 对幂零矩阵 $N$，有
$$
\exp(\log(I+N))=I+N,\qquad
\log(\exp N)=N ,
$$
其中第一式的对数按上述有限和定义，第二式的对数按 $I+(\exp N-I)$ 的同一规则定义。

**证明。** 可以在超出固定次数的项全部令零的截断多项式代数 $\mathbb F[t]/(t^\ell)$ 中工作。标量幂级数
$$
\exp t=\sum_{k\ge0}\frac{t^k}{k!},\qquad
\log(1+t)=\sum_{k\ge1}\frac{(-1)^{k+1}}{k}t^k
$$
满足组合恒等式 $\exp(\log(1+t))=1+t$ 和 $\log(\exp t)=t$，作为零点附近收敛幂级数成立，因而每个次数的系数都相同。取模 $t^\ell$ 后，比较的有限系数恒等式仍成立；两个内层级数（第一式的 $\log(1+t)$、第二式的 $\exp t-1$）均无常数项，因此截断后的组合就是原组合的截断。将多项式自变量 $t$ 送到 $N$，因为 $N^\ell=0$，便得到保代数运算的评价映射，两个恒等式传到矩阵上。$\square$

这个验证使用的是同一个幂零矩阵的多项式，全部项天然交换；并没有把两个任意不交换矩阵的对数作标量式处理。若 $\ell=1$，即 $N=0$，对数为空和零，也符合两个公式。

## 46.2 每个可逆复矩阵都存在对数

**定义 46.2。** 对矩阵 $A$，称一个同阶矩阵 $L$ 为 $A$ 的对数，若 $\exp L=A$。上一章说明每个指数矩阵均可逆，所以可逆性是存在对数的必要条件。

**定理 46.3（复矩阵对数的存在）。** 每个可逆复矩阵 $A\in\mathbb C^{n\times n}$（$n\ge1$）都有复矩阵对数。

**证明。** 先取一个固定 Jordan 块 $J_m(\lambda)=\lambda I_m+N_m$，其中 $\lambda\ne0$（可逆性保证这一点）。选复标量 $\alpha$ 使 $e^\alpha=\lambda$。令
$$
L_\lambda=\alpha I_m+
\sum_{k=1}^{m-1}\frac{(-1)^{k+1}}k
\left(\frac{N_m}{\lambda}\right)^k .
$$
第一项和其余幂零多项式交换。由上一章的交换指数加法律与引理 46.1，
$$
e^{L_\lambda}=\lambda\left(I_m+\frac{N_m}{\lambda}\right)
=\lambda I_m+N_m.
$$
再对 $A$ 的每个 Jordan 块各选一个对应的标量对数并按上式计算，得到块对角矩阵 $\widetilde L$，满足 $e^{\widetilde L}=J$。若 $A=SJS^{-1}$，取 $L=S\widetilde L S^{-1}$，由指数的相似变换公式得 $e^L=A$。$\square$

**例 46.4。** 对矩阵
$$
A=\begin{pmatrix}2&1\\0&2\end{pmatrix},
$$
写为 $2(I+N/2)$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$N^2=0$。取实标量对数 $\log2$，就得到
$$
L=(\log2)I+\tfrac12 N
=\begin{pmatrix}\log2&1/2\\0&\log2\end{pmatrix}.
$$
确实 $e^L=2(I+N/2)=A$。另外令 $L'=L+2\pi i I$，因增添的是交换标量矩阵且指数为 $I$，同样有 $e^{L'}=A$。因此定理只给存在性，不给唯一性。

## 46.3 避开非正实轴时的主对数

在复数标量层面，如果 $\lambda\notin(-\infty,0]$，有唯一满足
$$
e^\alpha=\lambda,\qquad -\pi<\operatorname{Im}\alpha<\pi
$$
的标量 $\alpha$，称为主标量对数 $\operatorname{Log}\lambda$。对矩阵也可要求全部特征值都位于该水平开条带内。

**定理 46.5（主矩阵对数的存在与唯一性）。** 若复矩阵 $A$ 的谱与非正实轴无交，则存在唯一矩阵 $L$ 满足
$$
e^L=A,\qquad
\sigma(L)\subseteq\{z\in\mathbb C:-\pi<\operatorname{Im} z<\pi\}.
$$
称之为 $A$ 的主矩阵对数 $\operatorname{Log}A$。

**证明。** 存在性由定理 46.3 的 Jordan 块构造，在每个块中一律选 $\alpha=\operatorname{Log}\lambda$。每个块的幂零尾项不改变其唯一特征值 $\alpha$，所以所得对数的全部特征值在规定条带内。

唯一性设 $L$ 是任意满足条件的对数。由于 $A=\exp L$ 是 $L$ 的幂级数，$L$ 与 $A$ 交换。因此 $L$ 保持 $A$ 的每个广义特征空间
$$
E_\lambda=\ker(A-\lambda I)^n,
$$
这里 $\lambda$ 取 $A$ 的每个不同特征值，$n$ 是整个矩阵阶数。Jordan 分解给全空间为这些广义特征空间的直和。在固定的非零广义特征空间 $E_\lambda$ 上，$A_\lambda=A|_{E_\lambda}$ 只有一个特征值 $\lambda$，且 $N_\lambda=A_\lambda-\lambda I$ 幂零。

限制算子 $L_\lambda=L|_{E_\lambda}$ 也满足 $e^{L_\lambda}=A_\lambda$。由上一章的指数谱映射结论，$L_\lambda$ 的任何特征值 $\mu$ 都有 $e^\mu=\lambda$。又因 $E_\lambda$ 是 $L$ 不变子空间，限制算子的特征值属于 $L$ 的谱，故仍在规定条带内。标量主对数的唯一性迫使所有这些 $\mu$ 等于同一个 $\alpha=\operatorname{Log}\lambda$。因此
$$
K_\lambda=L_\lambda-\alpha I
$$
只含零特征值，由 Cayley–Hamilton 定理为幂零矩阵。又因它与标量矩阵交换，
$$
e^{K_\lambda}=\lambda^{-1}A_\lambda=I+\lambda^{-1}N_\lambda.
$$
用引理 46.1 对这一幂零指数取有限对数，得到
$$
K_\lambda=\log(I+\lambda^{-1}N_\lambda)
=\sum_{k\ge1}\frac{(-1)^{k+1}}k (\lambda^{-1}N_\lambda)^k,
$$
其中高次项严格为零，所以右端实际有限。于是 $L$ 在每个广义特征空间上的限制都被 $A$ 和唯一的标量主对数完全确定。广义特征空间的直和覆盖整个空间，故 $L$ 唯一。$\square$

唯一性条件是对 $\sigma(L)$ 的限制，而不只是要求对数与 $A$ 交换。事实上每个矩阵对数都与其指数交换，不能凭这一点选择唯一分支。

若 $A$ 为实矩阵且谱避开非正实轴，则 $\operatorname{Log}A$ 为实矩阵。理由是对主对数取逐元素复共轭，得到的矩阵仍有指数 $A$，其谱在共轭下仍留在该对称条带内；由定理唯一性，$\overline{\operatorname{Log}A}=\operatorname{Log}A$。这一论证不要求先手工为每对复 Jordan 块挑选实坐标。

## 46.4 实对数的存在条件与正定矩阵情形

对于实可逆矩阵，$\det A>0$ 是存在实矩阵对数的必要条件，因为上一章证明 $\det(e^L)=e^{\operatorname{tr}L}>0$ 对实 $L$ 成立。但正行列式不是充分条件。

取
$$
A=\operatorname{diag}(-1,-2).
$$
其行列式为 $2>0$。若 $e^L=A$ 且 $L$ 为实矩阵，则 $L$ 与 $A$ 交换。由于 $A$ 的两个实特征值不同，其两个一维实特征空间各自被 $L$ 保持，所以 $L$ 本身为实对角矩阵。实对角元素取指数均为正数，不可能得到 $A$ 的两个负对角元。因此这个矩阵没有实对数。相反，$-I_2$ 有实对数，因为对
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}
$$
有 $J^2=-I$，故 $e^{\pi J}=\cos(\pi)I+\sin(\pi)J=-I_2$。

这两例说明负特征值的重数和各特征空间的结构必须分别处理，而不能只看所有负特征值总个数。

**命题 46.6（实可对角化矩阵的实对数判据）。** 若实可逆矩阵 $A$ 可在实数域上对角化，则它存在实矩阵对数，当且仅当它的每个不同负特征值的特征空间维数均为偶数。

**证明。** 必要性：任何实对数 $L$ 与 $A$ 交换，故保持 $A$ 的每个实特征空间 $E_\lambda$。限制 $L$ 至固定负特征值 $\lambda$ 的特征空间，取指数得 $\lambda I$。若该空间维数为 $m$，则
$$
\lambda^m=\det(e^{L|_{E_\lambda}})=e^{\operatorname{tr}(L|_{E_\lambda})}>0.
$$
因 $\lambda<0$，这要求 $m$ 为偶数。

充分性：按实特征空间直和分别构造实对数。正特征值 $\lambda>0$ 对应的空间上取 $(\log\lambda)I$。负特征值 $\lambda<0$ 对应偶数维空间，选一组实基并两两成对，在每个二维对上取
$$
(\log|\lambda|)I_2+\pi J,\qquad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
由交换指数法则与旋转公式，其指数为 $|\lambda|(-I_2)=\lambda I_2$。合并全部空间上的这些块得到实矩阵 $L$，其指数在每个特征空间上等于 $A$ 的限制，故 $e^L=A$。$\square$

这只是实可对角化情形的完整判据。对一般实矩阵（尤其具有非平凡 Jordan 链的负实特征值），不能直接用特征空间维数偶数替代全部结构条件；上述证明充分性依赖每个实特征空间已组成整个空间的直和。

**命题 46.7（正定 Hermitian 矩阵的 Hermitian 对数）。** 若 $A=A^*\succ0$，则存在唯一 Hermitian 矩阵 $L$ 使 $e^L=A$，其值由 $A$ 的正交谱分解 $A=U\operatorname{diag}(\lambda_i)U^*$ 给出：
$$
L=U\operatorname{diag}(\log\lambda_i)U^* .
$$

**证明。** 因 $\lambda_i>0$，每个标量实对数都有定义，给定矩阵 $L$ Hermitian，且其谱上的每个指数恰为 $\lambda_i$。任意 Hermitian 对数的特征值全实，必位于定理 46.5 的主条带内，而 $A$ 的谱避开非正实轴，由主对数唯一性知只能是给出的该矩阵。$\square$

存在许多非 Hermitian 矩阵对数，即使 $A$ 正定也是如此；例如对 $I_n$，$0$ 与 $2\pi iI_n$ 都是复对数，只有前者是 Hermitian 对数。因此唯一性中的限制必须保留。

## 习题

<div data-mb-exercise="ch46-ex01">

**46.1** 取三阶标准幂零块 $N=\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix}$，写出 $\log(I+N)$，并直接用有限指数和验证其指数等于 $I+N$。

</div>

<div data-mb-exercise="ch46-ex02">

**46.2** 对 $A=\begin{pmatrix}3&2\\0&3\end{pmatrix}$ 求一个实矩阵对数，并说明它满足主条带条件从而是唯一的主矩阵对数；再给出一个不同的复矩阵对数。

</div>

<div data-mb-exercise="ch46-ex03">

**46.3** 设 $A=\operatorname{diag}(2,-2)$。证明它没有实矩阵对数，但仍存在复矩阵对数，写出一个具体对角形式。这里是否满足主矩阵对数的存在假设？

</div>

<div data-mb-exercise="ch46-ex04">

**46.4** 对两个实对角矩阵 $A_1=\operatorname{diag}(-2,-2,3)$ 和 $A_2=\operatorname{diag}(-2,-3,3)$，分别判断有无实矩阵对数，并对可实现的一方给出显式块矩阵对数。

</div>

<div data-mb-exercise="ch46-ex05">

**46.5** 对正定实对称矩阵 $A=\begin{pmatrix}2&1\\1&2\end{pmatrix}$，取其正交单位特征基，计算唯一实对称矩阵对数 $L$ 的各个元素。验证沿两个特征方向取指数可恢复原矩阵。

</div>
