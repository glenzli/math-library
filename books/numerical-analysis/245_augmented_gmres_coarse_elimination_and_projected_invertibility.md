# 第二百四十五章 增广 GMRES 的粗空间消元与投影算子的可逆性

重启 GMRES 可能丢掉过去若干步中已经得到的有价值方向。若问题不断重复出现，尤其是右端改变但系数矩阵相同，可以保留一个小的校正空间，再令 Krylov 搜索主要处理其余残量。这种增广与消元必须保持原方程的最小残量目标；盲目投影甚至会使原本可逆的系统变得无法继续求解。

## 245.1 粗空间与像空间是两个不同的空间

设 $A\in\mathbb R^{n\times n}$ 可逆，选取满列秩矩阵 $U_0\in\mathbb R^{n\times k}$，$0<k<n$，其列张成拟保留的校正空间 $\mathcal U$。定义像空间 $\mathcal C=A\mathcal U$。由于 $A$ 可逆，$AU_0$ 也满列秩，故存在薄 QR 分解

$$
AU_0=CR,\qquad C^TC=I_k,\qquad R\in\mathbb R^{k\times k}\ \text{可逆}.
$$

令 $U=U_0R^{-1}$，就有 $AU=C$。注意一般情况下 $\mathcal C$ 不等于 $\mathcal U$。设置 $P=I-CC^T$，它是到 $\mathcal C^\perp$ 的正交投影。

给定 $r_0=b-Ax_0$，首先用粗空间校正

$$
x_c=x_0+U C^T r_0 .
$$

则残量满足 $r_c=b-Ax_c=Pr_0$，并有

$$
\|r_c\|_2^2=\|r_0\|_2^2-\|C^T r_0\|_2^2 .
$$

确切地说，原粗空间中所有候选为 $x_0+U a$，残量平方为 $\|Pr_0\|_2^2+\|C^T r_0-a\|_2^2$；最优系数为 $a=C^T r_0$。可消去的残量部分来自**校正空间的矩阵像**，不是直接投影到 $\mathcal U$。这是重复方程中复用粗空间最基本的数学收益。

## 245.2 消去小系数，保留真正增广残量目标

希望再搜索一个新空间 $\mathcal V$。原始增广问题是

$$
\min_{a,\ y\in\mathcal V}\|r_0-Ca-Ay\|_2 .
$$

固定 $y$ 时，由正交投影和勾股恒等式，唯一最优粗系数为 $a=C^T(r_0-Ay)$。因此整个问题等价于

$$
\min_{y\in\mathcal V}\|Pr_0-PAy\|_2 .
$$

恢复原校正时务必保留粗系数对 $y$ 的依赖：

$$
x=x_c+(I-UC^TA)y,\qquad b-Ax=r_c-PAy.
$$

若只把 $y$ 加到 $x_c$ 而漏掉 $-UC^TAy$，原残量一般会多出 $-CC^TAy$，并不等于投影问题的残量。令 $Q=I-UC^TA$，则 $Q^2=Q$（使用 $C^TAU=I$）、$AQ=PA$，且 $QU=0$。它是定义于原变量中的斜投影，而 $P$ 是残量空间中的正交投影。

从 $r_c$ 开始，在 $\mathcal C^\perp$ 中对 $B=PA|_{\mathcal C^\perp}$ 作 Arnoldi 可以产生投影搜索空间；每次作用 $PA$ 后仍落在 $\mathcal C^\perp$ 中。若取得正交基 $V_m$ 及 $PA V_m=V_\ell\overline H_m$，在已知 $r_c=\beta V_\ell e_1$ 的条件下求解小最小二乘问题，并以 $x_c+Q V_m y_m$ 恢复校正，便真正最小化 $\mathcal U+\operatorname{ran}V_m$ 中的原方程残量。原矩阵作用 $AV_m$ 产生的 $C^TAV_m$ 可同时保留，避免恢复时再计算相同的作用。

## 245.3 何时投影限制算子仍然可逆

$PA$ 在全空间必然奇异，因为 $PAU=0$。不过真正投影迭代使用的是限制在 $\mathcal C^\perp$ 的算子 $B$。对 $y\in\mathcal C^\perp$，有

$$
By=0\quad\Longleftrightarrow\quad
Ay\in\mathcal C=A\mathcal U
\quad\Longleftrightarrow\quad y\in\mathcal U .
$$

所以

$$
\ker B=\mathcal U\cap\mathcal C^\perp .
$$

由于 $B$ 从有限维空间 $\mathcal C^\perp$ 映射到自身，$B$ 可逆当且仅当该交集为零，又当且仅当 $G=C^TU$ 可逆：若 $G t=0$，则 $Ut\in\mathcal U\cap\mathcal C^\perp$，并且 $U$ 满列秩。这个条件不是由 $A$ 可逆自动推出的。

例如 $A=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，$U=e_1$，$C=e_2$。则 $\mathcal C^\perp=\operatorname{span}\{e_1\}$，而 $P A e_1=0$。如果初始残量为 $e_1$，粗校正无法减少它，投影迭代只能沿 $e_1$ 搜索，仍然无法减少残量。原系统的精确校正 $e_2$ 存在，但这个受限制的投影搜索漏掉了它。此时不能凭借原方程可逆性宣称投影算子必然良好，需要改变粗空间或选择不同的校正补空间。

另一个对比是 $A$ 对称正定。此时若 $u\in\mathcal U\cap\mathcal C^\perp$，就有 $u\perp A\mathcal U$，特别是 $u^TAu=0$，推出 $u=0$。故限制投影算子可逆，且对 $y\in\mathcal C^\perp$，$y^TPAy=y^TAy>0$（$y\ne0$），也保持限制空间的对称正定性。非对称时这些正性质一般不再成立。

## 245.4 用小矩阵认证限制逆的尺度

令 $G=C^TU$ 非奇异。对任意 $w\in\mathcal C^\perp$，要求 $By=w$，即 $P A y=w$ 且 $C^Ty=0$。第一个条件等价于 $Ay=w+Ct$，所以

$$
y=A^{-1}w+Ut .
$$

代入第二个条件得到 $t=-G^{-1}C^TA^{-1}w$，因此有显式限制逆

$$
B^{-1}w=(I-UG^{-1}C^T)A^{-1}w .
$$

于是

$$
\|B^{-1}\|_2\le
(1+\|U\|_2\|G^{-1}\|_2)\|A^{-1}\|_2 .
$$

这里的逆范数是限制空间的诱导范数。该界能够从原矩阵的逆范数上界以及小矩阵 $G$ 的最小奇异值下界得到一个保守的条件性证书。若 $G$ 的最小奇异值极小，即使粗投影能立即消去大量残量分量，随后限制系统也可能具有明显的放大风险。与粗校正的即时残量收益不同，限制空间的适用性需要独立检查。

## 245.5 精确不变空间为什么可以去掉一组谱

若 $\mathcal U$ 是 $A$ 的不变子空间且 $A$ 可逆，则 $A\mathcal U=\mathcal U$，所以 $\mathcal C=\mathcal U$。取正交补基 $W$，令 $[C,W]$ 为正交矩阵。由于不变性，有

$$
[C,W]^TA[C,W]=
\begin{pmatrix} C^TAC&C^TAW\\0&W^TAW\end{pmatrix}.
$$

限制投影算子在 $W$ 基中的矩阵就是 $W^TAW$。对块上三角的特征多项式取行列式可知，原矩阵的特征值（按代数重数）是两个对角块的特征值的并。因此若粗空间精确包含某一组不变谱方向，相应谱块不再出现在投影限制问题中。

例如对角矩阵 $A=\operatorname{diag}(10^{-4},1,2)$，取 $\mathcal U=\operatorname{span}\{e_1\}$，限制系统的谱仅为 $1,2$。虽然原粗校正系数需要按 $10^{-4}$ 的逆尺度计算，对其余方向的迭代已不必再处理该极小特征值。近似不变空间则只能通过实际残量、投影逆尺度和原方程关系来验收，不能无条件声称恰好消去了指定特征值。

## 习题

<div data-mb-exercise="ch245-ex01">

取 $A=\operatorname{diag}(4,1,2)$、$U_0=e_1$、$r_0=(8,1,2)^T$、$x_0=0$。求归一化的 $U,C$、粗校正及其残量，验证残量平方下降量，并给出限制算子在标准补空间中的矩阵。

</div>

<div data-mb-exercise="ch245-ex02">

设 $A=\begin{pmatrix}2&1\\0&1\end{pmatrix}$、$U=(1/2,0)^T$、$C=e_1$、$r_0=(3,2)^T$、$x_0=0$。设新方向为 $y=e_2$，计算正确恢复的增广校正及真实残量；与直接取 $x_c+y$ 比较。

</div>

<div data-mb-exercise="ch245-ex03">

构造一个可逆正交的二阶矩阵及一维粗空间，使限制投影算子恒为零。选择一个粗校正后仍非零的残量，解释其无法由该投影搜索消去的原因。

</div>

<div data-mb-exercise="ch245-ex04">

在 $AU=C,C^TC=I$ 的条件下，设 $\|A^{-1}\|_2\le4$、$\|U\|_2\le2$、$\sigma_{\min}(C^TU)\ge1/5$。认证限制逆范数上界。该证书如何用于投影系统的误差估计？

</div>

<div data-mb-exercise="ch245-ex05">

设 $A=\begin{pmatrix}2&1&3\\0&2&4\\0&0&5\end{pmatrix}$，粗空间为 $\operatorname{span}\{e_1,e_2\}$。证明该空间不变，比较原矩阵和投影限制算子的特征值，并解释为何即使粗谱有非平凡 Jordan 块，谱去除结论仍然成立。

</div>

[本章习题解答](SOLUTIONS.md#第二百四十五章)
