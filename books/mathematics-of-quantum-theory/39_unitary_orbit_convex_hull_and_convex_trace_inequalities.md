# 第三十九章　酉共轭的凸混合、谱主序与凸函数的迹不等式

第三十八章确定了一个 Hermitian 矩阵的全部可能对角向量。这里提高一个层次：不再只看对角元，而是询问对固定矩阵的所有酉共轭取有限凸组合后，可能获得什么矩阵？主序再次给出精确答案；我们还会得到凸函数迹和不等式的一个完全初等证明。全章只使用有限维 Hermitian 谱与实数凸函数。

## 39.1　酉轨道的凸包

对固定 $A=A^*$，记

$$
 \mathcal O(A)=\{UAU^*:U^*U=UU^*=I\},\qquad
 \mathcal C(A)=\operatorname{conv}\mathcal O(A).
$$

凸包指有限凸组合，即 $\sum_{j=1}^m p_jU_jAU_j^*$，其中 $p_j\ge0$、$\sum_jp_j=1$。对任意 Hermitian 矩阵 $H$，用 $\lambda(H)$ 表示其降序实谱。

**定理 39.1（谱主序的轨道凸包刻画）。** 对有限维 Hermitian 矩阵 $A,B$，有

$$
 B\in\mathcal C(A)\quad\Longleftrightarrow\quad
                \lambda(B)\prec\lambda(A).
 \tag{39.1}
$$

实际上满足右端条件时，一个至多含 $n$ 项的酉共轭凸组合已经足够。

**证明。** 若 $B=\sum_jp_jU_jAU_j^*$，则 $\operatorname{tr}B=\operatorname{tr}A$。由定理38.2，对任意秩 $k$ 正交投影 $P$，

$$
 \operatorname{tr}(PB)=\sum_jp_j\operatorname{tr}(PU_jAU_j^*)
       \le\sum_jp_j S_k(\lambda(A))=S_k(\lambda(A)).
$$

再对 $P$ 取最大值，得所有部分和界。

反过来设右端成立。由谱定理及定理38.3，存在酉共轭 $C=UAU^*$，其对角元正好是 $\lambda(B)$。记 $\omega=\exp(2\pi i/n)$，并设

$$
 T=\operatorname{diag}(1,\omega,\ldots,\omega^{n-1}).
$$

对于任意矩阵 $C$，$T^jCT^{-j}$ 的 $(r,s)$ 元素是 $C_{rs}\omega^{j(r-s)}$。由于 $\sum_{j=0}^{n-1}\omega^{j(r-s)}$ 在 $r=s$ 时为 $n$，在 $r\ne s$ 时为零，

$$
 \frac1n\sum_{j=0}^{n-1}T^jCT^{-j}
       =\operatorname{diag}(\lambda(B)).
 \tag{39.2}
$$

$n=1$ 时该式是恒等式。再选择酉矩阵 $V$ 使 $B=V\operatorname{diag}(\lambda(B))V^*$，从而

$$
 B=\frac1n\sum_{j=0}^{n-1}(VT^jU)A(VT^jU)^* .
$$

每个括号内均为酉矩阵，结论成立。证毕。

上式只是固定输入矩阵 $A$ 到固定目标 $B$ 的存在性结论，没有关于给定线性映射对所有输入同时可写成同一酉混合的普遍断言。

例如 $A=\operatorname{diag}(6,0,0)$，其三个循环排列共轭的均匀混合是 $2I_3$。该结果也符合主序关系 $(2,2,2)\prec(6,0,0)$。相反 $\operatorname{diag}(7,0,-1)$ 与 $A$ 迹同为六，但最顶端谱值七过大，不可能由这些凸混合得到。

## 39.2　用折线函数检测谱的主序

对实向量 $x$ 和阈值 $t\in\mathbb R$，令

$$
 H_x(t)=\sum_{i=1}^n(x_i-t)_+,\qquad
             z_+=\max(z,0).
$$

函数 $H_x$ 是一条凸折线，其斜率在没有坐标等于 $t$ 时等于 $-\#\{i:x_i>t\}$。它把每一个坐标超过阈值多少的贡献相加。

**引理 39.2（部分和与阈值和的双向表示）。** 对 $S_k$ 的延续约定 $S_0=0$，有

$$
 H_x(t)=\max_{0\le k\le n}\bigl(S_k(x)-kt\bigr),\qquad
 S_k(x)=\min_{t\in\mathbb R}\bigl(kt+H_x(t)\bigr)
 \quad(1\le k\le n).
 \tag{39.3}
$$

**证明。** 把 $x$ 排序后，$S_k-kt$ 是前 $k$ 个 $x_i^\downarrow-t$ 的和。所有正项相加得到最大值；零项是否纳入无关。此为第一式。由第一式 $kt+H_x(t)\ge S_k(x)$。若 $1\le k<n$，任取 $x_{k+1}^\downarrow\le t\le x_k^\downarrow$ 使前 $k$ 项非负而其余非正，正好取得等号；若 $k=n$，任取 $t\le x_n^\downarrow$ 即可。证毕。

对总和相等的两个向量，由此立即得到

$$
 x\prec y\quad\Longleftrightarrow\quad
 H_x(t)\le H_y(t)\quad\text{对每个实数 }t.
 \tag{39.4}
$$

正向用最大值对每个部分和的单调性；逆向用最小值对阈值函数的单调性及原先的总和等式。若未假定总和相等，右侧相比还不足以给出主序定义中的等总和。

## 39.3　从主序到任意连续凸函数的迹比较

设 $f$ 是包含全部 $x_i,y_i$ 的区间上的实值凸函数。只需使用它在有限个实际坐标值处的值。将这些互异数值排成 $a_1<\cdots<a_m$；若只有一个不同值，结论显然。否则令

$$
 s_i=\frac{f(a_{i+1})-f(a_i)}{a_{i+1}-a_i}
      \quad(1\le i<m).
$$

凸性给 $s_1\le\cdots\le s_{m-1}$。穿过全部这些点的分段线性函数在 $[a_1,a_m]$ 上可写为

$$
 L(t)=f(a_1)+s_1(t-a_1)
      +\sum_{i=2}^{m-1}(s_i-s_{i-1})(t-a_i)_+.
 \tag{39.5}
$$

这个式子的斜率在每个 $a_i$ 跳变 $s_i-s_{i-1}$；从 $a_1$ 开始沿各相邻区间积分斜率，便可验证 $L(a_i)=f(a_i)$。

**定理 39.3（凸和比较）。** 若 $x\prec y$，则

$$
 \sum_i f(x_i)\le\sum_i f(y_i)
 \tag{39.6}
$$

对任意在上述区间上实值凸的 $f$ 成立。反过来，若对所有实值凸函数都有这个比较，则 $x\prec y$。特别地，当 $B\in\mathcal C(A)$ 时，由谱函数演算，

$$
 \operatorname{tr}f(B)\le\operatorname{tr}f(A).
 \tag{39.7}
$$

**证明。** 在有限谱点上使用 (39.5)，求和时常数项数目相等，线性项因总和相等抵消，其他项的系数非负且由 (39.4) 逐项不增，因此 (39.6) 成立。逆命题分别取 $f(t)=t$ 和 $f(t)=-t$ 得总和相等，再取所有 $f(t)=(t-a)_+$ 得阈值和界，从而由 (39.4) 获得主序。矩阵结论仅用 $\operatorname{tr}f(H)=\sum_i f(\lambda_i(H))$ 和定理39.1。证毕。

这个证明没有要求凸函数可微，也未把普通的标量凸函数误称为算子凸函数。矩阵不等号例如 $f(B)\le\sum_j p_j f(U_jAU_j^*)$ 一般需要另外的条件；这里得到的是迹比较。

## 39.4　严格凸性时的等号与几何边界

**推论 39.4。** 若 $x\prec y$，且 $f$ 在包含坐标的区间上严格凸，则 (39.6) 等号成立当且仅当 $x$ 是 $y$ 的排列。

**证明。** 由定理38.3与 (38.4) 可取双随机矩阵 $W$ 使 $x_i=\sum_jW_{ij}y_j$。逐行应用凸性，随后按列和为一求和，得 (39.6)。如果等号成立，则每一行的 Jensen 不等式都必须取等号，因为各差非负。严格凸性说明这一行的所有正权坐标 $y_j$ 必须相等，且等于 $x_i$。对每一个可能值 $a$，属于该值的列的权重总和为其出现次数；这些列全部权重只能流到满足 $x_i=a$ 的行，且这些行的全部权重也来自这些列。因此 $y_j=a$ 和 $x_i=a$ 的出现次数相同。各值均如此，两向量是排列。反向显然。证毕。

取 $f(t)=t^2$ 可知固定谱轨道的凸包中，平方迹最大值恰在轨道本身取得。若 $B\in\mathcal C(A)$ 且 $\operatorname{tr}B^2=\operatorname{tr}A^2$，其谱与 $A$ 完全相同，故 $B$ 自身与 $A$ 酉共轭。对于非负、迹一的密度矩阵，还可取 $f(t)=t\log t$（在零处延拓为零）得到 $-\operatorname{tr}(B\log B)\ge-\operatorname{tr}(A\log A)$，此处的标量严格凸性也给出相同的等号谱条件。这些是关于谱的陈述，不能单凭一个平方迹或一个熵值比较，反推出整个主序关系。

**例 39.5。** $x=(4,4,0)$ 与 $y=(5,2,1)$ 的总和都是八；$\sum_i x_i^2=32$，$\sum_i y_i^2=30$，但 $S_1(x)=4<5$、$S_2(x)=8>7$，故双方互不主序控制。单个凸函数比较可能给排序的一部分信息，而足以确定主序的是全部阈值函数比较。

**小结。** 固定 Hermitian 矩阵在酉共轭凸混合下的可达谱恰为主序下方的谱。有限谱的阈值折线及分段线性插值把谱几何与实数凸分析严密相连；严格凸性进一步识别与原矩阵具有相同谱的边界情况。

## 习题

<div data-mb-exercise="ch39-ex01">

令 $A=\operatorname{diag}(4,1,-2)$ 与 $B=\operatorname{diag}(3,2,-2)$。验证 $B\in\mathcal C(A)$，并只用两个坐标置换共轭写出一个凸组合。

</div>

<div data-mb-exercise="ch39-ex02">

对 $x=(3,1,-1)$，写出 $H_x(t)$ 的四段表达式。通过 (39.3) 求 $S_2(x)$，说明最小值在哪个阈值区间取得。

</div>

<div data-mb-exercise="ch39-ex03">

设 $x=(2,1,0)$、$y=(3,0,0)$。利用 (39.5) 对 $f(t)=t^3$ 在有限谱点上的折线计算，直接核对 (39.6)（只在区间 $[0,3]$ 考虑凸性）。

</div>

<div data-mb-exercise="ch39-ex04">

给定秩一迹一正半定矩阵 $A$，证明每个 $n$ 阶正半定迹一矩阵 $B$ 都属于 $\mathcal C(A)$。若 $B$ 的秩为 $r$，通过其谱展开构造恰含 $r$ 个正权项的表示，并证明少于 $r$ 项不可能。

</div>

<div data-mb-exercise="ch39-ex05">

设 $B\in\mathcal C(A)$ 且 $\operatorname{tr} B^2=\operatorname{tr} A^2$。若 $B=\sum_jp_jU_jAU_j^*$ 且所有 $p_j>0$，直接利用 Frobenius 范数证明每个 $U_jAU_j^*$ 都必须等于 $B$，而不需要重新使用主序的等号结论。

</div>
