# 第二十五章　无限循环覆盖只差一圈，为什么要用 Laurent 多项式记同调

映射环面的无限循环覆盖是曲面乘上一条实直线，作为普通空间它和一条纤维同伦等价。可是记下其覆盖变换以后，我们可以区分同一个纤维中的回路经过一圈单值变换发生了什么变化。于是一次同调不再只是一个自由整数群，而成为 Laurent 多项式环上的模。本章直接给出这个模的有限表示，并通过令一圈的形式符号具有指定周期来恢复有限循环覆盖的整同调。它也自然引出 Alexander 行列式，以及保持曲面定向的单值变换为什么产生互反多项式。最后将分别比较多项式、模和有限覆盖同调的分辨能力。

## 25.1 选择生成元后的 Laurent 模

设 $F$ 为亏格 $g\ge0$ 的闭连通定向曲面，$f:F\to F$ 是保定向同胚。沿用第五章映射环面 $T_f$ 的定义 $(x,1)\sim(f(x),0)$。取无限循环覆盖 $\widetilde T=F\times\mathbb R$，覆盖交换群的一个生成元为
$$
\delta(x,s)=(f(x),s-1).
\tag{25.1}
$$
它是第五章中沿实坐标增加一单位的生成元的逆，因此它经收缩到纤维后的作用正好是 $f$，不是 $f^{-1}$。以下固定这个选择以使记号一致。

令 $R=\mathbb Z[t,t^{-1}]$，即整系数 Laurent 多项式环。约定 $t$ 在 $H_1(\widetilde T;\mathbb Z)$ 上作用为 $\delta_\ast$，$t^{-1}$ 作用为逆覆盖变换。选取纤维一次整同调的基，令 $A=f_{\ast,1}\in GL_{2g}(\mathbb Z)$。投影 $(x,s)\mapsto x$ 是同伦等价，且与 $\delta$ 作用相容，所以同调模 $\mathcal H$ 的底层阿贝尔群为 $V=\mathbb Z^{2g}$，乘 $t$ 便是施行矩阵 $A$。

**定理 25.1（整数 Laurent 表示）。** 记 $r=2g$。$\mathcal H$ 作为 $R$ 模具有正合表示
$$
0\longrightarrow R^r\xrightarrow{tI-A}R^r
\longrightarrow\mathcal H\longrightarrow0.
\tag{25.2}
$$

**证明。** 从 $R^r$ 到 $V$ 定义求值映射：有限和 $\sum_{k\in\mathbb Z}t^kv_k$ 映为 $\sum_k A^kv_k$，这里 $v_k\in\mathbb Z^r$。负幂良定义，因为 $A^{-1}$ 也是整数矩阵。这个映射是 $R$ 线性的，且常数向量已经覆盖 $V$。任一形如 $(tI-A)w(t)$ 的向量求值为零，所以它因子化到 $R^r/(tI-A)R^r$。

反过来，在这个商中，每个常数列向量 $v$ 都满足 $tv=Av$，而 $t^{-1}v=A^{-1}v$，后一式可从对 $A^{-1}v$ 使用前一个关系并乘 $t^{-1}$ 得到。迭代这些等式表明每个 Laurent 向量与其求值得到的常数向量在商中有完全相同的类。因此商的任一求值为零的元素本身就是零类，求值与常数嵌入互逆。余核即为 $\mathcal H$。

最后 $tI-A$ 的行列式是首项系数一的次数 $r$ 多项式，不为零（$r=0$ 时是空行列式一）。Laurent 环是整环；若 $(tI-A)w=0$，左乘伴随矩阵得到 $\det(tI-A)w=0$，故 $w=0$。这证明左端也正合。

这里无需把 Laurent 整环当成主理想整环。我们直接利用已知的整同调纤维和单值变换构造了方阵表示。这个区分在后续一般空间的 Alexander 模中十分重要。

## 25.2 有限周期商与覆盖一次同调

在环 $R$ 中附加关系 $t^m=1$，相当于只保留经过 $m$ 次覆盖交换后重新回到原位置的信息。对应的模商为 $\mathcal H/(t^m-1)\mathcal H$。

**定理 25.2（有限周期商）。** 对 $m\ge1$，
$$
\mathcal H/(t^m-1)\mathcal H\simeq
\mathbb Z^r/(A^m-I)\mathbb Z^r,\qquad
H_1(T_{f^m};\mathbb Z)\simeq
\mathbb Z\oplus\mathcal H/(t^m-1)\mathcal H .
\tag{25.3}
$$
第二个直和中的自由 $\mathbb Z$ 来自底圆；它不是 Laurent 模中原来的一个常数项。

**证明。** 在底层整数群 $V$ 上，乘 $t^m-1$ 的作用为 $A^m-I$，因而模商的底层阿贝尔群恰是这个矩阵的整数余核。另一方面，第五章已经证明 $T_{f^m}$ 是 $m$ 层底圆循环覆盖，并由 Wang 正合段有
$$
0\longrightarrow\operatorname{coker}(I-A^m)
\longrightarrow H_1(T_{f^m};\mathbb Z)
\longrightarrow\mathbb Z\longrightarrow0.
$$
最右边的 $\mathbb Z$ 是 $H_0(F;\mathbb Z)$ 上的恒等单值变换留下的核。因为它是自由群，任取一个生成元的逆像即可分裂。又 $I-A^m$ 与 $A^m-I$ 像相同，得到（25.3）。这个结论的几何输入就是此前的第五章，并不是一般覆盖下所有同调都直接等于相应模商。

对于同一原因，整个覆盖的 $b_1$ 可由 $A^m-I$ 的秩算出：$b_1=1+\dim_{\mathbb Q}\ker(A^m-I)$。仅当 $A^m-I$ 可逆于 $\mathbb Q$ 时，挠子群阶才直接是 $|\det(A^m-I)|$。

## 25.3 Alexander 行列式与互反性

从（25.2）取表示矩阵的行列式，定义本章固定纤维化及生成元下的首一 Alexander 行列式
$$
\Delta_f(t)=\det(tI-A).
\tag{25.4}
$$
这是一次无限循环覆盖同调模的方阵表示行列式，次数 $r$。该特定矩阵来自有序纤维基，换纤维整数基相当于共轭 $A$，因而不改变它。若在表示式两端换 Laurent 可逆基，行列式只乘可逆转换矩阵的行列式，即 Laurent 环的单位 $\pm t^j$（整 Laurent 多项式乘积为一时，其最高和最低幂次的差必须为零）。下面始终使用这个首一正规形式。

**定理 25.3（闭定向曲面单值变换的互反性）。** 对上述保定向 $f$，
$$
t^{2g}\Delta_f(1/t)=\Delta_f(t).
\tag{25.5}
$$

**证明。** 定向曲面的一次整同调有非退化交数配对。选辛基后，其矩阵为 $J=\begin{pmatrix}0&I_g\\-I_g&0\end{pmatrix}$，保定向同胚保持有向交数，故 $A^\mathsf T J A=J$。因此 $A^{-1}=J^{-1}A^\mathsf T J$，逆矩阵与转置矩阵相似。又由交数给出的非退化交替二形式 $\omega$ 在 $A$ 下不变，它的 $g$ 次外幂 $\omega^{\wedge g}$ 非零，占据整个顶外幂，因而 $A$ 的行列式为一。$g=0$ 时这两条关于零阶矩阵的约定自动成立。

于是
$$
\begin{aligned}
t^{2g}\Delta_f(1/t)
&=\det(I-tA)\\
&=\det(A)\det(A^{-1}-tI)\\
&=\det(tI-A^{-1})\\
&=\det(tI-A^\mathsf T)=\Delta_f(t).
\end{aligned}
$$
第三个等号使用维数 $2g$ 为偶数，最后一步使用相似性及转置不改变行列式。这就证明了互反性。结果只用了闭定向曲面的交形式；对不保定向的单值变换，不能省略相应取向符号直接应用此式。

若改用反方向的覆盖生成元，作用将变成 $A^{-1}$，其特征多项式与 $A$ 相同。这是上述互反性的一个具体后果，并不意味着作为有指定生成元的整数模也必然彼此同构。

## 25.4 周期单位根如何读出覆盖的秩和阶

**定理 25.4（单位根乘积）。** 对整数 $m\ge1$，
$$
\det(A^m-I)=\prod_{\zeta^m=1}\Delta_f(\zeta).
\tag{25.6}
$$
乘积跨越全部 $m$ 个互异复单位根。覆盖一次同调的自由秩为
$$
b_1(T_{f^m})=1+\sum_{\zeta^m=1}
\dim_{\mathbb C}\ker(A-\zeta I).
\tag{25.7}
$$
当（25.6）不为零时，其绝对值等于挠子群的阶。

**证明。** 记 $A$ 的复特征值（按代数重数）为 $\lambda_1,\ldots,\lambda_r$。不需要先假设矩阵可对角化：复数域上三角化后，$A^m-I$ 仍为三角矩阵，对角项是 $\lambda_j^m-1$。对每个 $\lambda_j$，恒等式 $\lambda_j^m-1=\prod_{\zeta^m=1}(\lambda_j-\zeta)$ 成立，再对 $j$ 求乘积。交换乘积次序并把所有因子的符号翻过来，得到 $(-1)^{rm}\prod_{\zeta^m=1}\det(\zeta I-A)$。因 $r=2g$ 为偶数，即为（25.6）。

在复数域中 $t^m-1$ 没有重根。对于互异根 $\zeta$ 定义插值多项式
$$
p_\zeta(t)=\prod_{\substack{\eta^m=1\\\eta\ne\zeta}}
\frac{t-\eta}{\zeta-\eta}.
$$
它们在所有单位根上的值分别是对应的 Kronecker 指示，因此 $\sum_{\zeta^m=1}p_\zeta(t)=1$（次数小于 $m$ 的两个多项式在 $m$ 点相同）。又 $(t-\zeta)p_\zeta(t)$ 是 $t^m-1$ 的常数倍。若 $(A^m-I)v=0$，则
$$
v=\sum_{\zeta^m=1}p_\zeta(A)v,
\qquad (A-\zeta I)p_\zeta(A)v=0 .
$$
不同特征值的特征子空间线性独立；还可对它们的和分别作用 $p_\zeta(A)$ 直接分离。因此 $\ker(A^m-I)$ 是这些特征子空间的直和。其维数代入（25.3）即是（25.7）。行列式非零时整数余核有限，Smith 标准形给其阶等于行列式绝对值。

注意 $\Delta_f$ 的根重数是代数重数，而自由秩需要（25.7）中的几何重数。若某个单位根使（25.6）为零，行列式乘积不能告诉我们现存的有限挠群大小；必须继续求整数 Smith 形式。

**例。** 对环面丛，两个矩阵
$$
A=\begin{pmatrix}5&2\\2&1\end{pmatrix},\qquad
B=\begin{pmatrix}6&-1\\1&0\end{pmatrix}
$$
的行列式均为一、迹均为六，所以 Alexander 行列式同为 $t^2-6t+1$。两者减去单位阵的行列式均为负四，但前者的元素最大公因数为二，后者为一。因此
$$
H_1(T_A;\mathbb Z)\simeq\mathbb Z\oplus(\mathbb Z/2)^2,
\qquad
H_1(T_B;\mathbb Z)\simeq\mathbb Z\oplus\mathbb Z/4.
$$
由（25.3），两份整 Laurent 模不可能同构：若同构，则令 $t=1$ 后的商也应同构。这个例子具体展示了同多项式不代表同模；甚至第一次周期商就能区分它们。

关于无限循环覆盖及更一般的同调模，参阅 John Milnor，[Infinite cyclic coverings](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milncycl.pdf)。本章不假设任意三维流形的无限循环覆盖都具有曲面积的形状，也没有因此断定一般 Alexander 多项式可完整分类三维流形。

## 习题

<div data-mb-exercise="ch25-ex01">

取环面单值变换 $A=\begin{pmatrix}1&2\\0&1\end{pmatrix}$。写出 $R^2$ 上的表示关系，用它计算 $t^{-1}e_2$；再附加 $t^3=1$ 求对应有限覆盖的一次整同调。

</div>

<div data-mb-exercise="ch25-ex02">

设闭定向曲面的单值变换在一次同调上恰为 $A=-I_{2g}$。求 $\Delta_f$、偶数与奇数次所有循环覆盖的一次整同调；核对（25.6）何时为零。

</div>

<div data-mb-exercise="ch25-ex03">

给定环面单值变换 $A=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$。先由其多项式 $\Delta_f(t)$ 计算（25.6）在 $m=1,2,4$ 时的值，再根据几何重数决定自由秩。

</div>

<div data-mb-exercise="ch25-ex04">

比较单值变换 $A=I_2$ 与 $B=\begin{pmatrix}1&4\\0&1\end{pmatrix}$ 的多项式及第 $m$ 个周期商。说明为何即使同一个单位根的代数重数一致，自由秩也会不同。

</div>

<div data-mb-exercise="ch25-ex05">

设纤维是亏格二的闭定向曲面，单值变换在一次整同调上按两个把手的辛平面直和作用，矩阵为 $\operatorname{diag}(A,C)$，其中 $A=\begin{pmatrix}2&1\\1&1\end{pmatrix}$，$C=-I_2$。在这一给定假设下，求 $\Delta_f(t)$ 及 $m=1,2,3$ 的覆盖同调；比较自由秩与有限挠阶。

</div>
