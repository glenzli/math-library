# 习题解答

## 第一章

[返回本章习题](01_elementary_matrices_and_stable_steinberg_groups.md#习题)

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 在系数环 $R$ 中，$rs=E_{11}$ 而 $sr=E_{22}$。在 $E_3(R)$ 中用 (1.1) 得
$$
[e_{12}(r),e_{23}(s)]=e_{13}(rs)=e_{13}(E_{11}).
$$
只有外层的 $(1,3)$ 块改变，它的值为内层的矩阵单位 $E_{11}$。交换第二问的两个因子后，$[e_{31}(s),e_{12}(r)]=e_{32}(sr)$。取逆得 $[e_{12}(r),e_{31}(s)]=e_{32}(-E_{22})$。这一次改变的是外层的 $(3,2)$ 块，系数的相乘次序也相反。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 对每个 $i\ne j$，在 $\{1,\ldots,n\}$ 中可取 $p$ 区别于 $i,j$。于是
$$
e_{ij}(r)=[e_{ip}(r),e_{pj}(1)],\qquad
x_{ij}(r)=[x_{ip}(r),x_{pj}(1)].
$$
各组生成元都已落在相应的交换子子群，所以有限秩的两个群都完美。稳定群允许同样的第三个指标，对其全部生成元也适用。到阿贝尔群的同态将每个交换子送到单位，故这四种群的同态都只能是平凡同态。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** (1.2) 使 $g$ 与 $x_{14}(a)$ 交换。由 (1.4)，$g x_{24}(b)g^{-1}=x_{14}(rb)x_{24}(b)$，故
$$
gug^{-1}=x_{14}(a+rb)x_{24}(b).
$$
对第 $4$ 行，$g$ 与 $x_{42}(b)$ 交换，而 $g x_{41}(a)g^{-1}=x_{42}(-ar)x_{41}(a)$。同一行的生成元彼此交换，因此
$$
gvg^{-1}=x_{41}(a)x_{42}(b-ar).
$$
在第一式中新增系数是左乘 $r$，在第二式中则是右乘 $r$ 后取负。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** (1.2) 使两个位置 $(1,3),(2,3)$ 的生成元彼此交换，同一位置按加法合并。因此
$$
(R,+)\times(R,+)\longrightarrow\operatorname{St}_3(R),\qquad
(r,s)\longmapsto x_{13}(r)x_{23}(s)
$$
是满射到题设子群的同态。复合 $\pi_3$ 后，矩阵是 $I_3+rE_{13}+sE_{23}$。若为单位则 $r=s=0$，故所给同态在这个子群上给出所求同构。若这个元素在稳定化后变为单位，它的稳定矩阵像也是单位。因 $E_3(R)\hookrightarrow E(R)$ 是嵌入，原来的两个矩阵项仍须为零。故该子群上的稳定化映射单射。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 对两个坐标相乘，
$$
\begin{pmatrix}1&1\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\-1&1\end{pmatrix}
\begin{pmatrix}1&1\\0&1\end{pmatrix}
=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
该矩阵平方为 $-I_2$、四次幂为 $I_2$。块外 $\pi(w)$ 是单位矩阵，所以 $\pi(w^4)=I$，即 $w^4\in K_2(\mathbb Z)$。由定理 1.1，$w^4$ 与所有稳定 Steinberg 群元素交换，特别有 $[w^4,x_{13}(7)]=1$。

</div>

## 第二章

[返回本章习题](02_the_universal_central_extension.md#习题)

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 记 $(1,2),(2,3),(1,3)$ 的矩阵项分别为 $a,b,c$，用 $U(a,b,c)$ 表示矩阵。有
$$
U(a,b,c)U(a',b',c')
 =U(a+a',b+b',c+c'+ab').
$$
投影 $(a,b,c)\mapsto(a,b)$ 保乘法为 $\mathbb Z^2$ 的加法，且满射。核为 $U(0,0,c)$，乘法公式显示这些元素在中心。取底群元素 $(1,0),(0,1)$，提升 $U(1,0,0),U(0,1,0)$。正序乘积是 $U(1,1,1)$，反序乘积是 $U(1,1,0)$，两者相差中央因子 $U(0,0,1)$，后者就是它们的非平凡交换子。换提升也不改变这个交换子。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 取 $e_{15}(r)$、$e_{52}(1)$。它们都与 $e_{34}(s)$ 交换，且其交换子为 $e_{12}(r)$。令 $P,Q$ 提升这两个矩阵，$Z$ 提升 $e_{34}(s)$。因为各自的底群元素交换，$Z P Z^{-1}=P c$、$Z Q Z^{-1}=Q d$，其中 $c,d\in\ker\rho$ 居中。于是
$$
Z[P,Q]Z^{-1}=[Pc,Qd]=[P,Q].
$$
任意 $e_{12}(r)$ 的提升都与 $[P,Q]$ 相差一个中央元素，所以也与 $Z$ 交换。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 矩阵交换子给出 $\rho([X,Y])=e_{13}(ab)$、$\rho([Y,Z])=e_{24}(bc)$，且两个迭代交换子都映到 $e_{14}(abc)$。由于交换子只由两个因子的底群像决定，可以用指定提升替换 $[X,Y]$ 与 $Z$，或替换 $X$ 与 $[Y,Z]$。从而
$$
[[X,Y],Z]=[y_{13}(ab),y_{34}(c)],\qquad
[X,[Y,Z]]=[y_{12}(a),y_{24}(bc)].
$$
第一式用定理 2.3 的连续关系检验，取临时指标 $2$，得到 $[\widehat e_{12}(abc),\widehat e_{24}(1)]=y_{14}(abc)$。第二式取临时指标 $3$，得到 $[\widehat e_{13}(abc),\widehat e_{34}(1)]=y_{14}(abc)$。两种写法的同一性正是 (2.2) 的指标无关性。非交换系数的次序都是 $a$、$b$、$c$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 提升可任取为 $(b,e_{ip}(r)),(c,e_{pj}(1))$，其中 $b,c\in B$。直积分量分别取交换子。由于 $B$ 阿贝尔，(2.2) 给出 $(1,e_{ij}(r))$。若另有群同态 $f:\operatorname{St}(R)\to G$ 与投影相容，它的第一分量是到阿贝尔群 $B$ 的同态。每个 $x_{ij}(r)$ 都是交换子，所以第一分量恒为单位。第二分量由相容性等于 $\pi$，因而整个同态只可能是 $(1,\pi)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 记 $s:H\to G$ 为截面。对每个 $g\in G$，置 $h=\rho(g)$，则 $g s(h)^{-1}\in\ker\rho$，且这给出唯一分解 $g=z s(h)$。$z$ 居中且 $s$ 保乘法，故 $(z,h)\mapsto z s(h)$ 是从 $\ker\rho\times H$ 到 $G$ 的群同构。直积的任意交换子在第一分量为 $1$，所以若 $G$ 完美，必有 $\ker\rho=\{1\}$。因此 $\rho$ 为同构。$\operatorname{St}(R)$ 完美，故当 $K_2(R)$ 非平凡时，$\pi$ 无群同态截面。

</div>

## 第三章

[返回本章习题](03_steinberg_symbols_and_matsumoto_theorem.md#习题)

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 解答。** 对公式 (3.1) 的三个初等矩阵相乘，并将 $w_{12}(-1)$ 的像再乘到右边，得到如下三个矩阵在前三坐标的块：
$$
\pi(w_{12}(2))=
\begin{pmatrix}0&2&0\\-1/2&0&0\\0&0&1\end{pmatrix},
\quad
\pi(h_{12}(2))=\operatorname{diag}(2,1/2,1),
\quad
\pi(h_{13}(3))=\operatorname{diag}(3,1,1/3).
$$
后两者任一次序的乘积都等于 $\operatorname{diag}(6,1/2,1/3)$，所以它们的矩阵交换子为单位。因 $\pi$ 为同态，$[h_{12}(2),h_{13}(3)]$ 落在稳定核中。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 解答。** 由 (3.3)，$c_R(1,b)=c_R(1\cdot1,b)=c_R(1,b)^2$，消去一份得 $1$，第二参数为 $1$ 时同理。于是
$$
1=c_R(aa^{-1},b)=c_R(a,b)c_R(a^{-1},b),
$$
故倒数变成群逆。最后 $c_R(-1,b)^2=c_R((-1)^2,b)=c_R(1,b)=1$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 解答。** 当 $a=1$，$c_F(a,-a)=1$ 已由双线性推出。若 $a\ne1$，用 Steinberg 关系得 $c_F(a,1-a)=1$ 及 $c_F(a^{-1},1-a^{-1})=1$。第一参数取倒数会取群逆，故第二式也给 $c_F(a,1-a^{-1})=1$。由第二参数的双线性，
$$
c_F\!\left(a,\frac{1-a}{1-a^{-1}}\right)=1.
$$
分式等于 $-a$，得到第一结论。再把 $1=c_F(ab,-ab)$ 展开为
$$
c_F(a,-a)c_F(a,b)c_F(b,-b)c_F(b,a)
 =c_F(a,b)c_F(b,a),
$$
便得反对称的乘法形式。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 解答。** $(-2,-3)$ 两个参数都为负，像为 $-1$，所以 $c_{\mathbb R}(-2,-3)\ne1$。后两对各有一个正参数，像均为 $1$，这只确定了它们落在 $\ker\epsilon$。例取第一参数 $2$，第二参数 $-1=1-2$。它们的像也是 $1$，而 Steinberg 关系进一步直接给出 $c_{\mathbb R}(2,-1)=1$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 解答。** 系数同态保持 $h_{ij}(-1)$ 的指定词，故 $\xi$ 在 $\mathbb Q$ 中的像为 $c_{\mathbb Q}(-1,-1)$，在 $\mathbb R$ 中进一步送到 $c_{\mathbb R}(-1,-1)$。实数符号 $\epsilon$ 把最后一个类送到 $-1$，所以实数和有理数两处的类都非平凡。它们的平方都为 $1$，因为是 $\xi$ 的同态像。因此两处的像都恰有阶二，两个映射在这些二阶循环子群上分别为单射。

</div>
