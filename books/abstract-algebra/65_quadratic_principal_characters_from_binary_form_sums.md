# 第六十五章　二元二次型字符和与二次主系列特征标

上一章利用行列式字符核算子 $T$ 将非平凡二次主系列分解为两个等维不可约表示。本章计算相应的特征标。辅助迹 $\operatorname{tr}(T\pi(g))$ 可以表示为由 $v$ 与 $gv$ 的行列式确定的二元二次型在射影直线上的二次字符和。其非退化情形的字符和为零，秩一情形则给出非零项，因而只有非标量重根矩阵产生两个分量特征标值的差异。

## 65.1 投影与加权置换矩阵的迹

沿用[上一章的齐次模型和算子](64_quadratic_principal_series_and_signed_determinant_intertwiner.md)，$F=\mathbb F_q$、$q$ 为奇素数幂，$G=\operatorname{SL}_2(F)$，$\eta$ 是非平凡二次乘法字符且 $\eta(0)=0$。取 $s^2=q\eta(-1)$，两个不可约分量记为 $V_\pm$。

对任意 $g\in G$，因为 $P_\pm$ 与 $\pi(g)$ 对易，两个投影在其像上为恒等算子，在另一分量上为零，所以
$$
 \chi_\pm(g)
 =\operatorname{tr}(P_\pm\pi(g))
 =\frac12\left(\chi_I(g)\pm\frac{\operatorname{tr}(T\pi(g))}{s}\right),
 \tag{65.1}
$$
其中 $\chi_I$ 是整个二次主系列诱导表示 $I(\eta)$ 的特征标。

固定每条射影直线 $\ell$ 的非零代表 $v_\ell$。令 $e_\ell$ 为齐次函数基向量：在相应代表 $v_\ell$ 上取一，在其他代表上取零，并按齐次条件延拓。若 $gv_\ell=a_\ell v_{g\ell}$，$a_\ell\ne0$，则
$$
 \pi(g)e_\ell=\eta(a_\ell)e_{g\ell}.
$$
因为在 $v_{g\ell}$ 上的函数值为 $e_\ell(g^{-1}v_{g\ell})=e_\ell(a_\ell^{-1}v_\ell)=\eta(a_\ell)$，在其余代表上取零。因此 $\pi(g)$ 是一个加权置换矩阵，其迹为
$$
 \chi_I(g)=\sum_{\ell:g\ell=\ell}\eta(a_\ell),
 \tag{65.2}
$$
即对各固定直线所对应的特征值 $a_\ell$ 的二次字符值求和。

再计算复合算子的迹。对基向量 $e_\ell$，$T\pi(g)e_\ell=\eta(a_\ell)Te_{g\ell}$。其在 $\ell$ 上的坐标为
$$
 \eta(a_\ell)\eta(\det(v_\ell,v_{g\ell}))
 =\eta\big(\det(v_\ell,gv_\ell)\big).
$$
对所有对角元素求和，得到
$$
 \boxed{\operatorname{tr}(T\pi(g))=
 \sum_{\ell\in\mathbb P^1(F)}\eta(Q_g(v_\ell)),\qquad
 Q_g(v)=\det(v,gv).}
 \tag{65.3}
$$
如果将代表乘以非零标量 $a$，二次型值乘以 $a^2$，而二次字符不变，故右端与代表的选择无关。

## 65.2 二元二次型字符和的消去

首先证明一个一元恒等式。对于每个 $c\in F^\times$，
$$
 \boxed{\sum_{x\in F}\eta(x^2-c)=-1.}
 \tag{65.4}
$$
**证明。** 对于域中的每个 $b$，方程 $y^2=b$ 的解的数目为 $1+\eta(b)$，包括 $b=0$ 时恰有一个零解。因此方程 $y^2=x^2-c$ 的解对 $(x,y)$ 总数为 $q+\sum_x\eta(x^2-c)$。另一方面，它等价于 $(x-y)(x+y)=c$。因为特征为奇，线性变换 $(x,y)\mapsto(x-y,x+y)$ 可逆。$c\ne0$ 时，乘积为 $c$ 的有序域元素对恰有 $q-1$ 个（第一项可取任意非零元素，第二项唯一确定）。两种计数相等，即得结论。证毕。

**引理。** 若 $Q$ 是 $F^2$ 上非退化的二次型，其射影字符和为零：
$$
 \sum_{\ell\in\mathbb P^1(F)}\eta(Q(v_\ell))=0.
 \tag{65.5}
$$

**证明。** 在奇特征下，令 $B_Q(v,w)=(Q(v+w)-Q(v)-Q(w))/2$ 为二次型对应的对称双线性型，满足 $B_Q(v,v)=Q(v)$。在非退化情形，存在 $v$ 使 $Q(v)\ne0$：否则 $Q$ 恒为零，从极化公式知 $B_Q$ 恒为零，矛盾。取 $B_Q(v,\cdot)$ 的一维核中的非零向量 $w$，则 $v,w$ 线性无关；若 $Q(w)=0$，因 $B_Q(w,v)=0$，便有 $B_Q(w,\cdot)=0$，与非退化性矛盾。因此在此基下 $Q(x,y)=a x^2+b y^2$，其中 $a=Q(v),b=Q(w)$ 均非零。更换线性基使射影直线集合发生置换，而更换各代表不会改变二次字符值，故不影响射影和。

对 $y\ne0$，从 (65.4) 得
$$
 \sum_{x\in F}\eta(a x^2+b y^2)
 =\eta(a)\sum_{x\in F}\eta(x^2-(-b y^2/a))
 =-\eta(a),
$$
因为式 (65.4) 的参数非零。对 $y=0$，和为 $(q-1)\eta(a)$。因此对所有 $x,y$ 求和得到 $(q-1)\eta(a)-(q-1)\eta(a)=0$。零向量的贡献为零，且每条射影直线内 $q-1$ 个非零向量的二次字符值均相同，所以该总和恰为 $q-1$ 倍的射影和。由此 (65.5) 成立。证毕。

若 $Q$ 的秩为一，$Q$ 非零，仍可选 $v$ 使 $Q(v)\ne0$，再取 $B_Q(v,\cdot)$ 的一维核上的非零 $w$。由秩为一、$B_Q(v,w)=0$ 得 $Q(w)=0$；于是以 $v,w$ 为基，有 $Q(x,y)=cx^2$，其中 $c=Q(v)\ne0$。等价地，存在非零线性形式 $L$ 使 $Q=cL^2$。唯一的零射影直线为 $\ker L$，其余 $q$ 条射影直线上均有 $\eta(Q(v_\ell))=\eta(c)$，故
$$
 \sum_\ell\eta(Q(v_\ell))=q\eta(c).
 \tag{65.6}
$$
若 $Q=cL^2=c'(L')^2$ 且两个线性形式和系数均非零，则两线性形式的核相同。由于商空间为一维，必存在 $a\in F^\times$ 使 $L'=aL$，故 $c=c'a^2$；应用二次字符得 $\eta(c')=\eta(c)$。因此该符号与秩一表达式的选择无关。

![两个二元二次型的射影字符和值示意](assets/ch65-projective-quadratic-character-sums.svg)

图65.1　取 $F=\mathbb F_5$，比较秩一型 $Q_1(x,y)=y^2$ 与非退化型 $Q_2(x,y)=x^2+y^2$。对代表 $(t,1)$（有限坐标 $t$）和 $(1,0)$（无穷点）计算二次型值与二次字符值，两者的射影字符和分别为 $5$ 与 $0$。

## 65.3 矩阵类型与行列式二次型

写
$$
 g=\begin{pmatrix}a&b\\c&d\end{pmatrix},\qquad ad-bc=1.
$$
对列向量 $v=(x,y)^\mathsf T$，直接计算
$$
 Q_g(x,y)=\det\begin{pmatrix}x&ax+by\\y&cx+dy\end{pmatrix}
 =c x^2+(d-a)xy-b y^2 .
$$
它的判别式为
$$
 (d-a)^2+4bc=(a+d)^2-4(ad-bc)=(\operatorname{tr}g)^2-4 .
 \tag{65.7}
$$
这也是行列式一的矩阵特征多项式 $X^2-\operatorname{tr}(g)X+1$ 的判别式。于是：

- 若 $g$ 是标量矩阵，则 $Q_g$ 恒为零；反过来，三个系数全零也迫使 $b=c=0,a=d$，即标量。
- 若 $\operatorname{tr}(g)^2\ne4$，则对称系数矩阵为 $\begin{pmatrix}c&(d-a)/2\\(d-a)/2&-b\end{pmatrix}$，其行列式等于 $-((\operatorname{tr}g)^2-4)/4$，非零。故 $Q_g$ 非退化，射影字符和为零。
- 若 $\operatorname{tr}(g)^2=4$ 但 $g$ 非标量，则 $Q_g$ 非零且判别式为零。奇特征下对应的对称系数矩阵秩为一，故为式 (65.6) 的秩一情形。

后一情形的矩阵有重特征值 $\lambda=\pm1$。若 $g$ 非标量，固定非零特征向量 $v$，再选 $w$ 使 $\det(v,w)=1$。以 $v,w$ 为列的基变换矩阵属于 $G$，且新基下 $g$ 的矩阵为 $\begin{pmatrix}\lambda&b'\\0&\lambda\end{pmatrix}$，其中 $b'\ne0$（否则为标量）；它可以写成 $\lambda U(u)$，其中 $u=b'/\lambda\ne0$。特别地，当 $g=\lambda U(u)$ 时，
$$
 Q_g(x,y)=-\lambda u\, y^2 ,
 \tag{65.8}
$$
故 $\operatorname{tr}(T\pi(g))=q\eta(-\lambda u)$。若 $h\in G$，则 $Q_{hgh^{-1}}(v)=Q_g(h^{-1}v)$，因为 $\det h=1$。由射影直线上的求和不变性，所求迹及秩一型的二次字符符号在 $G$ 内共轭下不变。这与迹函数的共轭不变性一致。

## 65.4 两个不可约分量的完整特征标

固定 $s^2=q\eta(-1)$ 后，结合 (65.1)、(65.2)、(65.3) 与二次型计算，可计算出两个分量在每个群元素上的字符值。见下表，其中重根非标量一行写 $Q_g=c_0L^2$，$\lambda=\pm1$ 为重复特征值，$c_0\ne0$。
| 矩阵类型 | $\chi_I(g)$ | $\operatorname{tr}(T\pi(g))$ | $\chi_\pm(g)$ |
|---|---:|---:|---:|
| $g=\lambda I$ | $(q+1)\eta(\lambda)$ | $0$ | $(q+1)\eta(\lambda)/2$ |
| 分裂的两个不同特征值 $a,a^{-1}$ | $2\eta(a)$ | $0$ | $\eta(a)$ |
| 不可约二次特征多项式 | $0$ | $0$ | $0$ |
| 非标量重特征值 $\lambda$ | $\eta(\lambda)$ | $q\eta(c_0)$ | $\big(\eta(\lambda)\pm q\eta(c_0)/s\big)/2$ |

下面逐类说明。标量矩阵的所有射影直线都固定，且每个缩放因子都为 $\lambda$，所以诱导表示的迹是 $(q+1)\eta(\lambda)$，而 $Q_g=0$。具有两个不同域内特征值的矩阵恰有两个固定直线，缩放因子分别为 $a,a^{-1}$，因 $\eta(a^{-1})=\eta(a)$，诱导表示的迹是 $2\eta(a)$；判别式非零，附加迹为零。不可约二次情形没有射影固定点，且判别式非零，所以两个迹都是零。非标量重根矩阵只固定唯一特征直线，其特征值为 $\lambda$，给诱导迹 $\eta(\lambda)$；秩一二次型的射影和给出辅助迹 $q\eta(c_0)$。这四种类型覆盖全部 $g$，故上表给出两分量的完整字符值。并且 $c_0$ 的二次字符值在任意写法中相同，所以该公式不依赖秩一型的具体表达方式。

特别地，对非平凡的上幺幂矩阵 $U(u)$（$u\ne0$），由 (65.8) 与 $s^2=q\eta(-1)$，
$$
 \boxed{\chi_\pm(U(u))=\frac{1\pm s\,\eta(u)}2.}
 \tag{65.9}
$$
若 $u$ 从平方元素变为非平方元素，二次字符值由一变为负一，因此两分量的特征标值交换。奇数 $q\equiv1\pmod4$ 时 $s$ 可取实数 $\sqrt q$，特征标的这两个值是实数；$q\equiv3\pmod4$ 时 $s$ 可取 $i\sqrt q$，两值互为复共轭。因而在后一情形特征标值为非实数。

上述结果给出非平凡二次主系列分解的完整特征标信息：前两章已证明其分解为两个不等价不可约表示，重数均为一，本章进一步计算了两个分量的各群元素处的特征标值。但这不构成有限二阶群的全部不可约表示分类，不属于这种 Borel 一维字符诱导的其他系列仍需另行构造。

## 习题

<div data-mb-exercise="ch65-ex01">

在 $\mathbb F_5$ 上直接枚举 $x\in F$，计算 $\sum_x\eta(x^2-1)$ 与 $\sum_x\eta(x^2-2)$，验证式 (65.4)。

</div>

<div data-mb-exercise="ch65-ex02">

对于 $F=\mathbb F_5$ 中的二次型 $Q(x,y)=x^2+2y^2$，选择射影直线代表 $(t,1)$ 与 $(1,0)$，直接计算射影字符和并验证非退化消去引理。

</div>

<div data-mb-exercise="ch65-ex03">

设 $q=5$，选 $s=\sqrt5$。分别求两个分量在 $U(1)$、$U(2)$ 上的字符值，说明两个分量的特征标值如何交换。

</div>

<div data-mb-exercise="ch65-ex04">

设 $q=3$，选 $s=i\sqrt3$，计算 $\chi_\pm(U(1))$ 与 $\chi_\pm(-I)$，解释两个分量的中心作用为何相同。

</div>

<div data-mb-exercise="ch65-ex05">

在 $\mathbb F_7$ 中取 $g=H(2)=\operatorname{diag}(2,4)$。求 $Q_g(x,y)$，证明该型非退化，计算两个分量的特征标值并验证两者之和。

</div>
