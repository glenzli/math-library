# 第五百八十三章　Eckart–Young–Mirsky 低秩逼近：为什么保留最大的奇异值已经是全局最优？

一个大矩阵可能包含很多行列，但它的主要作用能够由少量输入输出方向描述。想用秩至多为 $k$ 的矩阵近似它，常见选择是只保留前 $k$ 个奇异值及相应的左右奇异向量。这个截断操作很容易计算出剩余的平方能量，但为什么另一组不同的 $k$ 个方向不能获得更小误差？本章不把这一结论当作数值算法的经验法则，而使用奇异值的子空间极小极大原理证明一个逐坐标下界：任何秩约束近似的残差奇异值，都不能低于原矩阵中被截断的一串奇异值。由此同时获得算子范数、Frobenius 范数、核范数及所有 Schatten 范数下的精确最优误差。

## 583.1 奇异值的子空间极小极大

对实矩阵 $A\in\mathbb R^{m\times n}$，设 $r=\min(m,n)$，排序奇异值为 $\sigma_1(A)\ge\cdots\ge\sigma_r(A)\ge0$。若 $n>r$，把奇异值在尾部补零直到第 $n$ 项。这扩充后的平方值正是 $n\times n$ 半正定矩阵 $A^{\mathsf T}A$ 的全部特征值。选择它的一组正交单位特征基 $v_1,\dots,v_n$，按这些特征值的不增序排列。

**定理 583.1（奇异值极小极大公式）**　对 $1\le j\le n$，
$$
 \sigma_j(A)=\min_{\substack{S\subseteq\mathbb R^n\\\dim S=n-j+1}}
      \max_{\substack{x\in S\\\|x\|=1}}\|Ax\|. \tag{583.1}
$$

**证明**　先取 $S_0=\operatorname{span}(v_j,\dots,v_n)$。对任何 $x=\sum_{i\ge j}\xi_i v_i$（$\|x\|=1$），
$$
 \|Ax\|^2=x^{\mathsf T}A^{\mathsf T}Ax
 =\sum_{i\ge j}\sigma_i(A)^2\xi_i^2\le\sigma_j(A)^2.
$$
取 $x=v_j$ 可达到等号，所以右端不大于 $\sigma_j(A)$。

反过来，对任意维数 $n-j+1$ 的 $S$，令 $T=\operatorname{span}(v_1,\dots,v_j)$。由于 $\dim S+\dim T=n+1$，交空间 $S\cap T$ 非零。取交空间中的一个单位向量 $x$，其特征基展开只含前 $j$ 项，故 $\|Ax\|^2\ge\sigma_j(A)^2$。因此每个 $S$ 上的最大值至少为 $\sigma_j(A)$，取最小即得另一方向。证毕。

这个公式即使奇异值有重根或零值仍成立，因为它只需要维数交叉和有序特征值。

## 583.2 低秩扰动留下的最低误差

给秩至多 $k$ 的矩阵 $B$，令 $E=A-B$。其核空间 $\ker B$ 的维数至少为 $n-k$；在此子空间上，$E$ 与 $A$ 完全相同。

**定理 583.2（截断尾谱的逐项下界）**　若 $\operatorname{rank}(B)\le k<r$，则对每个 $1\le j\le r-k$，
$$
 \sigma_j(A-B)\ge\sigma_{k+j}(A). \tag{583.2}
$$

**证明**　由式（583.1），选择一个维数 $n-j+1$ 的子空间 $S$，使残差 $E$ 在其单位球上的最大范数等于 $\sigma_j(E)$（可以取 $E^{\mathsf T}E$ 的后部特征子空间）。由维数不等式，
$$
 \dim(S\cap\ker B)\ge(n-j+1)+(n-k)-n=n-(j+k)+1.
$$
选其内恰有这个维数的子空间 $L$。对每个单位向量 $x\in L$，有 $Bx=0$，故 $\|Ax\|=\|Ex\|\le\sigma_j(E)$。将 $L$ 作为式（583.1）中第 $j+k$ 个奇异值的候选子空间，便得 $\sigma_{j+k}(A)\le\sigma_j(E)$。证毕。

特别取 $j=1$，得到任何秩 $k$ 近似的算子范数误差至少为 $\sigma_{k+1}(A)$；这反映第 $k+1$ 个独立输入方向无法全部被秩约束消去。逐项形式则比单一算子范数下界更强。

## 583.3 截断奇异值分解达到所有下界

设
$$
 A=\sum_{i=1}^r\sigma_i(A)u_i v_i^{\mathsf T}
$$
是一个奇异值分解。记其秩 $k$ 截断为
$$
 A_k=\sum_{i=1}^k\sigma_i(A)u_i v_i^{\mathsf T},
$$
当 $k=0$ 时为空和零矩阵，当 $k=r$ 时就是 $A$。

**定理 583.3（Eckart–Young–Mirsky 最优逼近）**　对 $0\le k<r$，任意 $1\le p<\infty$，
$$
 \min_{\operatorname{rank}B\le k}\|A-B\|_{S_p}
 =\left(\sum_{i=k+1}^r\sigma_i(A)^p\right)^{1/p},
$$
且对 $p=\infty$ 的算子范数有
$$
 \min_{\operatorname{rank}B\le k}\|A-B\|_{S_\infty}
 =\sigma_{k+1}(A). \tag{583.3}
$$
以上每个最小值都由同一候选 $A_k$ 达到。对于 $k\ge r$ 则最小误差为零。

**证明**　由定理 583.2，所有秩至多 $k$ 的 $B$ 都满足
$$
 \sum_{j=1}^r\sigma_j(A-B)^p
 \ge\sum_{j=1}^{r-k}\sigma_{k+j}(A)^p.
$$
取 $p$ 次方根得到有限 $p$ 的下界；$j=1$ 直接给算子范数下界。而 $A_k$ 的残差恰为 $\sum_{i=k+1}^r\sigma_i(A)u_i v_i^{\mathsf T}$，对应奇异值多重集就是原来尾部奇异值再加上必要的零值。直接计算其各种 Schatten 范数，恰等于相应下界。$A_k$ 秩至多为 $k$，因此确实达到最小值。证毕。

同样的逐项论证还给任意 Ky Fan $h$ 范数（$1\le h\le r$）下的精确误差：
$$
 \min_{\operatorname{rank}B\le k}K_h(A-B)
 =\sum_{i=k+1}^{\min(r,k+h)}\sigma_i(A).
$$
其实残差奇异值的向量逐坐标不小于截断残差的奇异值向量，故凡仅由这些非负奇异值决定且逐坐标不减的目标，都由 $A_k$ 同时最小化。本章不进一步假设某个任意酉不变目标具有这种单调性。

## 583.4 例子与最优解辨识

若原矩阵奇异值为 $(5,4,2,1)$，秩至多 2 的最优算子范数误差为 2，Frobenius 误差为 $\sqrt{2^2+1^2}=\sqrt5$，核范数误差为 $2+1=3$。三者均由保留奇异值 5、4 的同一个截断矩阵达到。

但“截断是最优”不意味着任意误差范数下最优解一定唯一。取 $A=\operatorname{diag}(3,1)$，秩限制为 1，最佳算子范数误差为 1。$A_1=\operatorname{diag}(3,0)$ 达到这个误差；另取 $B=\operatorname{diag}(2,0)$，残差 $\operatorname{diag}(1,1)$ 的算子范数也为 1，因此同样最优。另一方面它的 Frobenius 误差为 $\sqrt2>1$，并非最佳平方能量逼近。

若给一个相对平方能量容差 $\varepsilon\in[0,1]$，可选最小 $k$ 使尾和 $\sum_{i>k}\sigma_i^2\le\varepsilon\sum_i\sigma_i^2$。根据定理 583.3，没有秩更小的矩阵能够满足相同的平方能量误差要求。因此奇异值尾和不仅给一种构造的误差，也给矩阵压缩秩的必要下界。

## 583.5 习题

<div data-mb-exercise="ch583-ex01">

矩阵奇异值为 $(8,3,2,1)$。计算秩至多 1 的最优算子范数、Frobenius 范数、核范数误差。

</div>

<div data-mb-exercise="ch583-ex02">

设 $A$ 奇异值为 $(6,4,2)$。对任意秩至多 1 的 $B$，证明残差的第一、第二奇异值分别至少为 4、2。求它的 Ky Fan 2 范数误差下界，并说明能否取等。

</div>

<div data-mb-exercise="ch583-ex03">

对 $A=\operatorname{diag}(2,2,1)$，给出两种不同的秩 1 截断矩阵，并计算两者的 Frobenius 误差，说明为何重奇异值可能造成非唯一最优近似。

</div>

<div data-mb-exercise="ch583-ex04">

若矩阵奇异值为 $(4,3,1)$，允许平方 Frobenius 相对误差不超过 $1/10$，确定所需最小秩 $k$，证明更低秩不能达到要求。

</div>

<div data-mb-exercise="ch583-ex05">

证明奇异值为 $(5,2)$ 的矩阵不可能由任意秩 1 矩阵以严格小于 2 的算子范数误差近似。若该近似矩阵以不同于原最大奇异向量的方向构造，是否有可能突破这个界？

</div>
