# 第四十六章　矩阵对数的存在性与主对数唯一性

矩阵指数必为可逆矩阵。本章利用幂零矩阵的有限指数与对数多项式，证明每个可逆复矩阵均有矩阵对数，并在规定的谱条带条件下建立主矩阵对数的存在唯一性。随后讨论实对数的存在条件、实可对角化矩阵的判据及正定 Hermitian 矩阵的唯一 Hermitian 对数。

## 46.1 幂零代数中的有限指数和对数

固定 $\mathbb F=\mathbb R$ 或 $\mathbb C$。若矩阵 $N$ 幂零且 $N^\ell=0$，定义有限多项式
$$
\log(I+N)=\sum_{k=1}^{\ell-1}\frac{(-1)^{k+1}}k N^k .
$$
该多项式的值仍幂零，因为该多项式可分解为 $N$ 与另一关于 $N$ 的多项式之积。因此其矩阵指数亦可表示为有限和。

**引理 46.1（有限幂零互逆公式）。** 对幂零矩阵 $N$，有
$$
\exp(\log(I+N))=I+N,\qquad
\log(\exp N)=N ,
$$
其中第一式的对数按上述有限和定义，第二式的对数按 $I+(\exp N-I)$ 的同一规则定义。

**证明。** 考虑截断多项式代数 $\mathbb F[t]/(t^\ell)$ 中的运算。标量幂级数
$$
\exp t=\sum_{k\ge0}\frac{t^k}{k!},\qquad
\log(1+t)=\sum_{k\ge1}\frac{(-1)^{k+1}}{k}t^k
$$
满足组合恒等式 $\exp(\log(1+t))=1+t$ 和 $\log(\exp t)=t$，作为零点邻域内收敛的幂级数恒等式成立，故两边对应次数的系数相同。取模 $t^\ell$ 后，相应有限系数恒等式仍成立；两个内层级数（第一式的 $\log(1+t)$、第二式的 $\exp t-1$）均无常数项，因此截断运算与上述复合相容。令多项式自变量 $t$ 取值为 $N$，因为 $N^\ell=0$，得到保代数运算的求值映射，故两个组合恒等式对幂零矩阵成立。$\square$

这个验证使用的是同一个幂零矩阵的多项式，各项彼此交换；该方法不直接适用于两个不交换矩阵的对数运算。若 $\ell=1$，即 $N=0$，有限对数为空和，即零矩阵，也符合两个公式。

## 46.2 复矩阵对数的存在性

**定义 46.2（矩阵对数）。** 对矩阵 $A$，称一个同阶矩阵 $L$ 为 $A$ 的对数，若 $\exp L=A$。上一章说明矩阵指数均可逆，所以可逆性是存在对数的必要条件。

**定理 46.3（复矩阵对数的存在）。** 每个可逆复矩阵 $A\in\mathbb C^{n\times n}$（$n\ge1$）都有复矩阵对数。

**证明。** 先考察任一 Jordan 块 $J_m(\lambda)=\lambda I_m+N_m$，其中 $\lambda\ne0$（此条件由可逆性保证）。选取复标量 $\alpha$ 使 $e^\alpha=\lambda$。令
$$
L_\lambda=\alpha I_m+
\sum_{k=1}^{m-1}\frac{(-1)^{k+1}}k
\left(\frac{N_m}{\lambda}\right)^k .
$$
标量矩阵项与幂零多项式项交换。由上一章的交换指数加法律与引理 46.1，
$$
e^{L_\lambda}=\lambda\left(I_m+\frac{N_m}{\lambda}\right)
=\lambda I_m+N_m.
$$
对 $A$ 的各 Jordan 块分别选取标量对数并应用上述公式，得到块对角矩阵 $\widetilde L$，满足 $e^{\widetilde L}=J$。若 $A=SJS^{-1}$，取 $L=S\widetilde L S^{-1}$，由指数的相似变换公式得 $e^L=A$。$\square$

**例 46.4（二阶 Jordan 块的矩阵对数）。** 对矩阵
$$
A=\begin{pmatrix}2&1\\0&2\end{pmatrix},
$$
写为 $2(I+N/2)$，其中 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$、$N^2=0$。取实标量对数 $\log2$，就得到
$$
L=(\log2)I+\tfrac12 N
=\begin{pmatrix}\log2&1/2\\0&\log2\end{pmatrix}.
$$
直接计算得 $e^L=2(I+N/2)=A$。另取 $L'=L+2\pi i I$，因增量为标量矩阵，其指数为 $I$，同样有 $e^{L'}=A$。因此上述定理只保证矩阵对数存在，而不保证唯一性。

## 46.3 主矩阵对数的存在唯一性

对复标量，若 $\lambda\notin(-\infty,0]$，有唯一满足
$$
e^\alpha=\lambda,\qquad -\pi<\operatorname{Im}\alpha<\pi
$$
的标量 $\alpha$，定义为主标量对数 $\operatorname{Log}\lambda$。对矩阵对数可施加所有特征值属于该水平开条带的条件。

**定理 46.5（主矩阵对数的存在与唯一性）。** 若复矩阵 $A$ 的谱与非正实轴无交，则存在唯一矩阵 $L$ 满足
$$
e^L=A,\qquad
\sigma(L)\subseteq\{z\in\mathbb C:-\pi<\operatorname{Im} z<\pi\}.
$$
称之为 $A$ 的主矩阵对数 $\operatorname{Log}A$。

**证明。** 存在性由定理 46.3 的 Jordan 块构造，在各 Jordan 块上取 $\alpha=\operatorname{Log}\lambda$。每个块的幂零多项式项不改变其标量部分的特征值 $\alpha$，所以所得对数的全部特征值在规定条带内。

为证唯一性，设 $L$ 是任意满足条件的对数。由于 $A=\exp L$ 是 $L$ 的幂级数，$L$ 与 $A$ 交换。因此 $L$ 保持 $A$ 的每个广义特征空间
$$
E_\lambda=\ker(A-\lambda I)^n,
$$
其中 $\lambda$ 遍历 $A$ 的每个不同特征值，$n$ 是整个矩阵阶数。由 Jordan 分解得全空间为这些广义特征空间的直和。在固定的非零广义特征空间 $E_\lambda$ 上，$A_\lambda=A|_{E_\lambda}$ 仅有一个不同特征值 $\lambda$，且 $N_\lambda=A_\lambda-\lambda I$ 幂零。

限制算子 $L_\lambda=L|_{E_\lambda}$ 也满足 $e^{L_\lambda}=A_\lambda$。由上一章的指数谱映射结论，$L_\lambda$ 的任何特征值 $\mu$ 都有 $e^\mu=\lambda$。又因 $E_\lambda$ 是 $L$ 不变子空间，限制算子的特征值属于 $L$ 的谱，故仍在规定条带内。标量主对数的唯一性迫使所有这些 $\mu$ 等于同一个 $\alpha=\operatorname{Log}\lambda$。因此
$$
K_\lambda=L_\lambda-\alpha I
$$
全部特征值均为零，由 Cayley–Hamilton 定理为幂零矩阵。又因幂零矩阵与标量矩阵交换，
$$
e^{K_\lambda}=\lambda^{-1}A_\lambda=I+\lambda^{-1}N_\lambda.
$$
用引理 46.1 对这一幂零指数应用有限对数，得到
$$
K_\lambda=\log(I+\lambda^{-1}N_\lambda)
=\sum_{k\ge1}\frac{(-1)^{k+1}}k (\lambda^{-1}N_\lambda)^k,
$$
其中高次项严格为零，所以右端为有限和。于是 $L$ 在每个广义特征空间上的限制都被 $A$ 和唯一的标量主对数唯一确定。由于全空间为各广义特征空间的直和，故 $L$ 唯一。$\square$

唯一性条件是对 $\sigma(L)$ 的限制，而不只是要求对数与 $A$ 交换。事实上每个矩阵对数都与其指数交换，仅凭交换性不能选定矩阵对数的唯一分支。

若 $A$ 为实矩阵且谱避开非正实轴，则 $\operatorname{Log}A$ 为实矩阵。理由是对主对数取逐元素复共轭，得到的矩阵仍有指数 $A$，复共轭保持该对称开条带，因此其谱仍在条带内；由定理唯一性，$\overline{\operatorname{Log}A}=\operatorname{Log}A$。该证明无需对非实共轭 Jordan 块显式构造实基。

## 46.4 实矩阵对数与 Hermitian 对数

对于实可逆矩阵，$\det A>0$ 为实矩阵具有实对数的必要条件，因为上一章证明 $\det(e^L)=e^{\operatorname{tr}L}>0$ 对实 $L$ 成立。正行列式并非充分条件。

取
$$
A=\operatorname{diag}(-1,-2).
$$
其行列式为 $2>0$。若 $e^L=A$ 且 $L$ 为实矩阵，则 $L$ 与 $A$ 交换。由于 $A$ 的两个实特征值不同，相应两个一维实特征空间均被 $L$ 保持，所以 $L$ 为实对角矩阵。实对角元素取指数均为正数，不能得到 $A$ 的两个负对角元。因此这个矩阵没有实对数。相反，$-I_2$ 有实对数，因为对
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}
$$
有 $J^2=-I$，故 $e^{\pi J}=\cos(\pi)I+\sin(\pi)J=-I_2$。

上述例子表明，实对数的存在性依赖各不同负特征值对应的空间结构，不能仅由全部负特征值的总重数判定。

**命题 46.6（实可对角化矩阵的实对数判据）。** 若实可逆矩阵 $A$ 可在实数域上对角化，则它存在实矩阵对数，当且仅当它的每个不同负特征值的特征空间维数均为偶数。

**证明。** 必要性：任何实对数 $L$ 与 $A$ 交换，故保持 $A$ 的每个实特征空间 $E_\lambda$。将 $L$ 限制于固定负特征值 $\lambda$ 的特征空间，该限制的指数为 $\lambda I$。若该空间维数为 $m$，则
$$
\lambda^m=\det(e^{L|_{E_\lambda}})=e^{\operatorname{tr}(L|_{E_\lambda})}>0.
$$
因 $\lambda<0$，必有 $m$ 为偶数。

充分性：沿实特征空间的直和分解分别构造实对数。正特征值 $\lambda>0$ 对应的空间上取 $(\log\lambda)I$。负特征值 $\lambda<0$ 对应偶数维空间，选取实基，并按每两个基向量分为一组，在各二维子空间上取
$$
(\log|\lambda|)I_2+\pi J,\qquad
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$
由交换指数法则与旋转公式，其指数为 $|\lambda|(-I_2)=\lambda I_2$。合并各特征空间上的对数块，得到实矩阵 $L$，其指数在每个特征空间上等于 $A$ 的限制，故 $e^L=A$。$\square$

该命题给出可在实数域上对角化的矩阵的完整判据。对一般实矩阵（尤其具有非平凡 Jordan 链的负实特征值），不能仅凭各负特征值的特征空间维数为偶数判定实对数存在性；上述证明充分性依赖每个实特征空间已组成整个空间的直和。

**命题 46.7（正定 Hermitian 矩阵的 Hermitian 对数）。** 若 $A=A^*\succ0$，则存在唯一 Hermitian 矩阵 $L$ 使 $e^L=A$，其值由 $A$ 的正交谱分解 $A=U\operatorname{diag}(\lambda_i)U^*$ 给出：
$$
L=U\operatorname{diag}(\log\lambda_i)U^* .
$$

**证明。** 因 $\lambda_i>0$，每个标量实对数都有定义，所定义的 $L=U\operatorname{diag}(\log\lambda_i)U^*$ 为 Hermitian 矩阵。由矩阵指数的相似变换公式及对角矩阵指数的逐项计算，$e^L=U\operatorname{diag}(e^{\log\lambda_i})U^*=U\operatorname{diag}(\lambda_i)U^*=A$；这里使用同一酉谱基而不仅是比较两个矩阵的谱。任意 Hermitian 对数的特征值全实，必位于定理 46.5 的主条带内，而 $A$ 的谱避开非正实轴，由主对数的唯一性可知，该 Hermitian 对数等于所列矩阵。$\square$

即使 $A$ 正定，仍可存在非 Hermitian 矩阵对数。例如对 $I_n$，$0$ 与 $2\pi iI_n$ 都是复对数，只有前者是 Hermitian 对数。故 Hermitian 对数的唯一性不能推广到任意矩阵对数。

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
