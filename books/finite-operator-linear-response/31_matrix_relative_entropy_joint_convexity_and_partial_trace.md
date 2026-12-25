# 第三十一章　从矩阵透视到相对熵：联合凸性、偏迹与强次可加性

第三章定义了正矩阵状态之间的相对熵，并由非负性得到 Gibbs 变分原理。过去的论证主要比较固定参考态与候选态；现在若两个状态同时发生混合，相对熵怎样改变？或者在张量积空间中忽略一个坐标因子，它是否可能增加？本章将上一章的负对数透视应用到 Hilbert–Schmidt 算子空间，从而证明矩阵相对熵联合凸性、偏迹下的单调性和熵的强次可加性。全文先在严格正定输入中工作，以保证对数全部存在。

## 31.1　将非交换矩阵变成一对交换的乘法算子

在 $n\times n$ 复矩阵空间中使用 Hilbert–Schmidt 内积 $\langle X,Y\rangle=\operatorname{tr}(X^*Y)$。对任意正定矩阵 $A,B$，定义
$$
 \mathcal R_A X=XA,\qquad \mathcal L_B X=BX.
$$
两者在此空间上都是正定自伴算子，且 $\mathcal R_A\mathcal L_B=\mathcal L_B\mathcal R_A$，无论 $A,B$ 本身是否交换。由谱分解可知其谱函数满足
$$
 \log\mathcal R_A=\mathcal R_{\log A},\qquad
 \log\mathcal L_B=\mathcal L_{\log B}.
$$
例如取 $A$ 的正交特征基 $v_j$，固定任意标准正交基 $e_i$，秩一矩阵 $e_iv_j^*$ 构成 Hilbert–Schmidt 正交基，而 $\mathcal R_A$ 在这些方向的特征值就是 $A$ 的对应特征值。左乘情形同理。

对不必归一化的 $A,B>0$，记
$$
 D(A\Vert B)=\operatorname{tr} A(\log A-\log B).
 \tag{31.1}
$$
当 $\operatorname{tr}A=\operatorname{tr}B=1$，它与第三章的相对熵一致。对不归一输入则可能是负数，例如 $B=2A$，故不在这里对任意正定输入声称非负性。

**引理 31.1（相对熵的矩阵透视表示）。** 记 $I_n$ 为矩阵空间中的单位矩阵向量，上一章的透视运算作用于正定算子 $\mathcal R_A,\mathcal L_B$，则
$$
 D(A\Vert B)=\langle I_n,\mathscr P(\mathcal R_A,\mathcal L_B)I_n\rangle .
 \tag{31.2}
$$

**证明。** 由于两个乘法算子交换，它们可同时正交对角化。在共同谱上由标量对数性质，
$$
 -\log(\mathcal R_A^{-1/2}\mathcal L_B\mathcal R_A^{-1/2})
 =\log\mathcal R_A-\log\mathcal L_B .
$$
并且该差与 $\mathcal R_A$ 交换，故
$$
 \mathscr P(\mathcal R_A,\mathcal L_B)
 =\mathcal R_A(\log\mathcal R_A-\log\mathcal L_B).
$$
作用在 $I_n$ 上得 $(\log A-\log B)A$，内积就是其迹。迹循环性给 (31.1)，从而得 (31.2)。证毕。

使用的是左右乘**算子**的可交换性，而不是把 $A,B$ 本身假定可交换。因此这个表示保留了不交换输入的全部信息。

## 31.2　同时混合两个输入时，相对熵联合凸

**定理 31.2（有限正矩阵相对熵的联合凸性）。** 若 $A_i,B_i>0$ 同维，$w_i\ge0$、$\sum_iw_i=1$，则
$$
 D\left(\sum_iw_iA_i\,\middle\Vert\,\sum_iw_iB_i\right)
 \le\sum_i w_i D(A_i\Vert B_i).
 \tag{31.3}
$$
且 $D(cA\Vert cB)=cD(A\Vert B)$ 对 $c>0$ 成立。

**证明。** 由左乘、右乘算子对对应输入的线性性，
$\mathcal R_{\sum w_iA_i}=\sum w_i\mathcal R_{A_i}$
且 $\mathcal L_{\sum w_iB_i}=\sum w_i\mathcal L_{B_i}$。应用定理30.4（权重为零的项省略）得
$$
 \mathscr P(\mathcal R_{\sum w_iA_i},\mathcal L_{\sum w_iB_i})
 \le\sum_i w_i\mathscr P(\mathcal R_{A_i},\mathcal L_{B_i}).
$$
对固定的单位矩阵向量 $I_n$ 取二次型，由引理31.1即得 (31.3)。齐次性来自透视的齐次性；等价地，也可将 $\log(cA)=\log A+(\log c)I$ 代入定义，使两个额外项抵消。证毕。

此外对任何酉矩阵 $U$，有酉不变性
$D(UAU^*\Vert UBU^*)=D(A\Vert B)$，因为谱函数与酉变换交换，迹保持。若 $C>0$ 是另一张量因子的矩阵，则在 $A$ 和 $C$ 的张量积特征基上验证出
$$
 \log(A\otimes C)=\log A\otimes I+I\otimes\log C.
$$
于是
$$
 D(A\otimes C\Vert B\otimes C)
 =D(A\Vert B)\operatorname{tr}C.
 \tag{31.4}
$$
两式直接来自谱定义，均不要求 $A$ 与 $B$ 可交换。

## 31.3　偏迹等价于在一个张量因子上的有限酉平均

设 $\mathcal H=\mathbb C^m$、$\mathcal K=\mathbb C^n$，对 $\mathcal H\otimes\mathcal K$ 上的矩阵 $X$，取 $\mathcal K$ 的标准正交基 $e_j$（$0\le j<n$），写
$X=\sum_{j,k}X_{jk}\otimes e_je_k^*$，其中 $X_{jk}$ 都作用在 $\mathcal H$。定义偏迹 $\operatorname{tr}_{\mathcal K}X=\sum_j X_{jj}$。若 $X>0$，偏迹仍正定，因为对任意非零 $u\in\mathcal H$，
$$
 u^*(\operatorname{tr}_{\mathcal K}X)u
 =\sum_j(u\otimes e_j)^* X(u\otimes e_j)>0 .
$$

**引理 31.3（有限酉平均）。** 在 $\mathcal K$ 上取酉算子
$$
 S e_j=e_{j+1\ \mathrm{mod}\ n},\qquad
 Z e_j=\omega^j e_j,\quad \omega=e^{2\pi\mathrm i/n}.
$$
对任意 $X$，
$$
 \frac1{n^2}\sum_{p,q=0}^{n-1}
 (I\otimes S^pZ^q)X(I\otimes S^pZ^q)^*
 =(\operatorname{tr}_{\mathcal K}X)\otimes\frac{I_n}n.
 \tag{31.5}
$$

**证明。** 线性性允许逐个矩阵单位 $e_je_k^*$ 验证。首先用 $Z^q$ 合同，该单位乘上 $\omega^{q(j-k)}$；$q$ 的均匀平均由有限等比级数给 $\delta_{jk}$，因此只留下 $X_{jj}\otimes e_je_j^*$。再对 $S^p$ 平均，$e_je_j^*$ 被均匀移到所有 $e_ke_k^*$，平均为 $I_n/n$。于是剩下 $\sum_jX_{jj}\otimes I_n/n$，由偏迹定义即得右式。$n=1$ 时只有恒等项，结论也成立。证毕。

这里并未把偏迹本身认作方阵上的酉平均；酉平均保留了原空间维数，必须在偏迹结果后张量上归一化单位矩阵，才与左侧处在同一空间。

## 31.4　相对熵在偏迹下不会增加

**定理 31.4（正定输入的偏迹单调性）。** 对 $\mathcal H\otimes\mathcal K$ 上的 $A,B>0$，
$$
 D(\operatorname{tr}_{\mathcal K}A
       \Vert\operatorname{tr}_{\mathcal K}B)
 \le D(A\Vert B).
 \tag{31.6}
$$

**证明。** 对 $A,B$ 同时实施引理31.3的有限酉平均。由定理31.2联合凸性与酉不变性，平均后的两个输入的相对熵不超过各酉变换输入相对熵的平均，而后者恰等于 $D(A\Vert B)$。由 (31.5)，两平均后输入是
$(\operatorname{tr}_{\mathcal K} A)\otimes I_n/n$
与 $(\operatorname{tr}_{\mathcal K} B)\otimes I_n/n$。再用 (31.4) 及 $\operatorname{tr}(I_n/n)=1$，左端即 (31.6) 的偏迹相对熵。证毕。

取等的一类简单情形是 $A=A_0\otimes C,B=B_0\otimes C$，其中 $C>0,\operatorname{tr}C=1$；由 (31.4) 两边相等。但定理并未断言这是全部取等情形，不应把它误读为偏迹相对熵取等的充要条件。

类似地，若固定一组相互正交的投影 $P_i$、$\sum_iP_i=I$，令 $\Pi(A)=\sum_iP_iAP_i$。将投影编号为 $j=0,\ldots,r-1$，选取 $U=\sum_{j=0}^{r-1}e^{2\pi\mathrm i j/r}P_j$（$r$ 为投影数），则 $\Pi(A)$ 为 $r$ 个 $U^kAU^{-k}$ 的平均，按块验证和上述相位平均一致。由联合凸性及酉不变性也有 $D(\Pi(A)\Vert\Pi(B))\le D(A\Vert B)$；正定性由平均正定矩阵保持。

## 31.5　熵的强次可加性

对任意正定迹一矩阵 $\rho$，记 $S(\rho)=-\operatorname{tr}\rho\log\rho$。设现在有三个有限维张量因子 $U,V,W$，$\rho_{UVW}>0$、$\operatorname{tr}\rho_{UVW}=1$。用 $\rho_{UV},\rho_{VW},\rho_V$ 表示对应偏迹后的边缘矩阵，它们仍正定且迹一。尤其本节的 $U,V,W$ 是空间标签，不是上一节的酉算子。

**定理 31.5（强次可加性）。** 对上述严格正定状态有
$$
 S(\rho_{UV})+S(\rho_{VW})
 \ge S(\rho_V)+S(\rho_{UVW}).
 \tag{31.7}
$$
该不等式还可延拓到半正定迹一矩阵。

**证明。** 把 (31.6) 应用于
$A=\rho_{UVW}$、$B=I_U\otimes\rho_{VW}$，忽略因子 $W$。第二个输入一般不归一化，但前面允许任意正定输入，故合法。偏迹后两个输入分别为 $\rho_{UV}$ 与 $I_U\otimes\rho_V$，所以
$$
 D(\rho_{UV}\Vert I_U\otimes\rho_V)
 \le D(\rho_{UVW}\Vert I_U\otimes\rho_{VW}).
$$
由 $\log(I_U\otimes C)=I_U\otimes\log C$，以及偏迹定义，
$$
 \begin{aligned}
 D(\rho_{UV}\Vert I_U\otimes\rho_V)
  &= S(\rho_V)-S(\rho_{UV}),\\
 D(\rho_{UVW}\Vert I_U\otimes\rho_{VW})
  &= S(\rho_{VW})-S(\rho_{UVW}).
 \end{aligned}
$$
移项得到 (31.7)。

若 $\rho_{UVW}\ge0$、迹一但奇异，令 $\rho_\varepsilon=(1-\varepsilon)\rho_{UVW}+\varepsilon I/N$，其中 $N=\dim(\mathcal H_U\otimes\mathcal H_V\otimes\mathcal H_W)$、$0<\varepsilon<1$。它正定且迹一，故 (31.7) 已证。因有限维偏迹连续，各边缘趋于相应原边缘；Hermitian 特征值连续，且 $-x\log x$ 在 $[0,1]$ 上可连续延拓至 $x=0$，所以四个熵都连续。取 $\varepsilon\downarrow0$ 得半正定情形。证毕。

这段延拓只使用熵自身的连续性，没有假设任意奇异的 $D(A\Vert B)$ 是有限或连续的。本章未建立一般奇异参考矩阵的相对熵公式，因而不会将该延拓错误用到不满足支撑条件的相对熵比较。

## 习题

<div data-mb-exercise="ch31-ex01">

**31.1　相对熵与共同缩放。** 取 $A=\operatorname{diag}(1,3)$、$B=\operatorname{diag}(2,2)$，分别求 $D(A\Vert B)$ 与 $D(2A\Vert 2B)$。再给出一个不归一输入的负相对熵例子。

</div>

<div data-mb-exercise="ch31-ex02">

**31.2　同时混合的严格不等式。** 设 $A_0=\operatorname{diag}(3/4,1/4),A_1=\operatorname{diag}(1/4,3/4)$，而 $B_0=B_1=I_2/2$，取等权混合。算出 (31.3) 的两侧，并用第三章非负性与等号条件验证严格性。

</div>

<div data-mb-exercise="ch31-ex03">

**31.3　两维酉平均的显式计算。** $X=\begin{pmatrix}a&b\\c&d\end{pmatrix}$，取 $n=2,m=1$，写出引理31.3的四项平均并验证得到 $(a+d)I_2/2$。

</div>

<div data-mb-exercise="ch31-ex04">

**31.4　忽略独立的不同边缘。** 若 $A=A_0\otimes C$、$B=B_0\otimes E$ 且四个因子均正定迹一，先证明 $D(A\Vert B)=D(A_0\Vert B_0)+D(C\Vert E)$，再确定 (31.6) 是否且何时取等。

</div>

<div data-mb-exercise="ch31-ex05">

**31.5　强次可加性与普通次可加性。** 将 (31.7) 应用于 $\rho_{UVW}=\rho_U\otimes\rho_V\otimes\rho_W$，证明取等；再令因子 $V$ 为一维，推出两因子熵的普通次可加性。

</div>

[查看本章题解](SOLUTIONS.md#第三十一章)
