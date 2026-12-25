# 第一百六十六章　相干解析层与局部有限展示

全纯函数不但可以解局部方程，也能作为定义局部空间、线丛和更多线性几何对象的系数。如果只看一个点处的芽环，二十八章的 Noether 性能保证每个理想有限生成，但仍不能保证在附近同时用有限个全纯函数描述这些关系。相干解析层正是为这个邻域上的有限性而引入的对象。本章先用几个明确的局部展示说明层结构的必要性，再把相干性作为解析对象的有限计算原则，用它在局部构造核、像、余核等层。

## 166.1　层、芽与正合性

设 $X$ 为复流形，记 $\mathcal O_X$ 为全纯函数层。对每个开集 $U\subset X$，给定全纯函数环 $\mathcal O_X(U)$；若 $V\subset U$ 为开集，则有自然限制映射。一般的 $\mathcal O_X$ 模层 $\mathcal F$ 给每个开集一个 $\mathcal O_X(U)$ 模 $\mathcal F(U)$，限制与模结构相容，并满足两条层公理：局部一致则整体一致；开覆盖上的局部截面若在交集上相等，则可唯一拼成整体截面。

点 $x$ 的芽模是直极限 $\mathcal F_x=\varinjlim_{x\in U}\mathcal F(U)$，所以两截面的芽相等指它们在 $x$ 的某个更小邻域上相等。$\mathcal O_{X,x}$ 在局部坐标下是收敛幂级数芽环。层同态由与限制相容的局部模同态构成；两个层同态的相等性可由每一点处的芽映射相等判断。如果

$$
                  \mathcal E\xrightarrow{u}\mathcal F
                              \xrightarrow{v}\mathcal G
\tag{166.1}
$$

在每个芽模处满足 $\operatorname{im}u_x=\ker v_x$，则称此列在 $\mathcal F$ 处正合。像层一般不是给各开集简单取 $u_U(\mathcal E(U))$ 得到的预层，而是其层化；局部属于像的截面可能无法在整个开集被同一个原截面提升。类似地，商层 $\mathcal F/\mathcal E$ 是相应预层商的层化，芽模为普通的商模。

比如在 $\mathbb C$ 上，令 $\mathcal I=z\mathcal O$ 为原点理想层。序列

$$
 0\longrightarrow \mathcal O\xrightarrow{\;\cdot z\;}
     \mathcal O\longrightarrow\mathcal O/\mathcal I\longrightarrow0
\tag{166.2}
$$

是层正合列：乘以 $z$ 在每个芽环单射，商层芽按定义为普通商。离开原点时 $z$ 是局部单位，商层的芽是零；原点处商是 $\mathbb C$，由取值产生。这个层是支撑在一处的非零层，不能误读为一个正秩的全纯向量丛。

## 166.2　局部有限展示和相干性

称 $\mathcal F$ 在每个点附近有限生成，如果有一个邻域 $U$、有限数目的截面 $s_1,\ldots,s_r\in\mathcal F(U)$，它们在 $U$ 的每个点的芽处生成 $\mathcal F$。这等价于层满射 $\mathcal O_U^r\to\mathcal F|_U$。若还能用有限个关系在某局部统一描述这个满射的核，即有正合列

$$
             \mathcal O_U^a\xrightarrow{A}\mathcal O_U^r
                        \longrightarrow\mathcal F|_U\longrightarrow0 ,
\tag{166.3}
$$

称为局部有限展示。矩阵 $A$ 的每项是 $U$ 上的全纯函数。注意上述层满射仅表示每个芽可由这些截面组合，未直接提供全域提升。

称 $\mathcal F$ 相干，如果它局部有限生成，并且对任何局部全纯层同态 $\mathcal O_U^s\to\mathcal F|_U$（$s$ 有限），其核层局部有限生成。因此相干性不仅要求某一组生成元的关系可有限表示，还要求任何有限组局部截面所满足的关系可有限表示。

这一性质对解析几何的基本系数层不是单个芽环 Noether 性的形式后果，因为需要在一个邻域内同时控制附近各点。我们把下面的经典结果作为本章额外输入。

**外部输入定理（Oka 相干性定理）。** 在复流形 $X$ 上，对于任意有限阶全纯矩阵 $A:\mathcal O_U^a\to\mathcal O_U^r$，其核层在 $U$ 内每点附近有限生成；亦即 $\mathcal O_X$ 是相干的系数层（其有限秩自由模层相干）。

在局部方程复杂甚至奇异时，证明邻域上的这一有限性需要真正的多复变结果。这里使用定理，不把 Weierstrass 除法对单个芽的结论冒充完整相干性定理。下面证明的是由此出发的模层运算规则。

**定理 166.1。** 在复流形上，模层相干当且仅当局部有限展示。

**证明。** 若 $\mathcal F$ 相干，局部取有限生成元，得到 $\mathcal O_U^r\to\mathcal F|_U$ 满射；根据定义，该满射的核局部有限生成，适当缩小邻域后即得 (166.3)。

反之，设局部已有 (166.3)，对任意给定有限列生成映射（不必满射）$T:\mathcal O_U^s\to\mathcal F|_U$，先在指定点 $x$ 附近将标准基的有限多个像截面提升到 $\mathcal O_U^r$。因为 (166.3) 的后一个映射在芽处满射，每项都能在某邻域提升，有限多个邻域取交后即可同时提升，且缩小邻域使确实有交换图。把这些提升组成矩阵 $L:\mathcal O_U^s\to\mathcal O_U^r$。于是

$$
 \ker T=\operatorname{pr}_1 \ker(L,-A),\qquad
 (L,-A):\mathcal O_U^s\oplus\mathcal O_U^a\longrightarrow\mathcal O_U^r.
\tag{166.4}
$$

等式是像层意义的，在芽处验证：$T(b)=0$ 等价于 $Lb$ 属于 $\operatorname{im}A$，等价于存在 $c$ 使 $Lb-Ac=0$。由 Oka 相干性定理，右边那个矩阵的核局部有限生成，因此投影像层也局部有限生成（投影有限个生成元即可）；这正是 $\ker T$。所以 $\mathcal F$ 满足相干性定义。证毕。

## 166.3　相干层的核、像与余核

**定理 166.2。** 若 $\mathcal F,\mathcal G$ 相干、$T:\mathcal F\to\mathcal G$ 为全纯模层同态，则 $\ker T,\operatorname{im}T,\operatorname{coker}T$ 都相干。

**证明。** 在指定点附近取两层有限展示

$$
 \mathcal O^a\xrightarrow{A}\mathcal O^r\to\mathcal F\to0,\qquad
 \mathcal O^b\xrightarrow{B}\mathcal O^s\to\mathcal G\to0 .
$$

如同定理 166.1 的证明，可在缩小的同一个开邻域提升 $\mathcal O^r$ 的有限多个标准基在 $\mathcal G$ 中的像，得到全纯矩阵 $L:\mathcal O^r\to\mathcal O^s$，使 $T$ 被 $L$ 实现。先看 $\operatorname{coker}T$，它有局部有限展示

$$
 \mathcal O^b\oplus\mathcal O^r\xrightarrow{(B,L)}
                  \mathcal O^s\longrightarrow\operatorname{coker}T
                              \longrightarrow0.
\tag{166.5}
$$

因为模掉 $\mathcal G$ 中的像等同于在 $\mathcal O^s$ 中同时模掉原关系和由 $L$ 给出的像向量。故余核相干。

再看 $\ker T$，$\mathcal O^r$ 中映到 $\ker T$ 的原像为 $\ker(\mathcal O^r\to\mathcal G)$，由相干性（或 (166.4)）局部有限生成。于是它在 $\mathcal F$ 中的像 $\ker T$ 也局部有限生成。取局部有限生成满射 $\mathcal O^c\to\ker T$，与嵌入 $\ker T\hookrightarrow\mathcal F$ 复合。因为 $\mathcal F$ 相干，复合映射的核局部有限生成；又由于嵌入是单射，这就是 $\mathcal O^c\to\ker T$ 的核。因此得到核层的局部有限展示，故相干。

最后，$\operatorname{im}T$ 是 $\mathcal G\to\operatorname{coker}T$ 的核，前面已经证明余核相干，复用核的结论即知像相干。所有计算都是芽模处的核、像、余核，所以无需假定任一层正合列在全局截面处仍然正合。证毕。

## 166.4　典型对象：向量丛、理想与厚化

对全纯向量丛 $E$（有限秩），其全纯截面层在每一点附近同构于有限秩自由层 $\mathcal O^r$，因此相干。若有限列全纯函数 $f_1,\ldots,f_m$ 在某开集定义了理想层 $\mathcal I$，则 $\mathcal O^m\to\mathcal O$ 的矩阵行为 $(f_1,\ldots,f_m)$，$\mathcal I$ 是其像，故相干，$\mathcal O/\mathcal I$ 也是相干层。对于局部由有限列方程定义且相容的解析子空间，可在各坐标邻域上使用这一构造。

注意同一个零点集合可以配备不同的理想层。比如在 $\mathbb C$ 上取 $\mathcal I_1=(z)$、$\mathcal I_2=(z^2)$。两个商层都支撑在原点；但其原点芽模为

$$
 \mathcal O_{\mathbb C,0}/(z)\cong\mathbb C,\qquad
 \mathcal O_{\mathbb C,0}/(z^2)\cong\mathbb C[\varepsilon]/(\varepsilon^2).
\tag{166.6}
$$

第二个商中 $z$ 的类不为零、平方却为零。它记录的不仅是某处函数的值，还记录同一处函数的一阶 Taylor 系数。而对两个商模进一步模掉极大理想 $(z)$，得到的点纤维均为一维，所以仅比较点纤维的普通维数也会丢失其厚化信息。

这样的商层是下一章全纯插值的正确载体：给点指定函数值或指定有限阶 Taylor 数据，可统一看成给相应商层一个截面。

## 习题

<div data-mb-exercise="ch166-ex01">

**练习 166.1。** 对 $\mathcal O_{\mathbb C}/(z^3)$，写出原点芽商的向量空间基和乘法，并确定其在每个非零点的芽模。

</div>

<div data-mb-exercise="ch166-ex02">

**练习 166.2。** 在 $\mathbb C^2$ 上求映射 $\mathcal O^2\to\mathcal O$、$(a,b)\mapsto za+wb$ 的核层，写出理想层 $(z,w)$ 的一个具体局部有限展示。

</div>

<div data-mb-exercise="ch166-ex03">

**练习 166.3。** 对任意层有限展示 (166.3) 及同态 $T:\mathcal O_U^s\to\mathcal F|_U$，说明为何在某个指定点附近可取提升矩阵 $L$，并在芽处证明 (166.4)。

</div>

<div data-mb-exercise="ch166-ex04">

**练习 166.4。** 在 $\mathbb C$ 上令 $Q_2=\mathcal O/(z^2)$、$Q_3=\mathcal O/(z^3)$。考察自然商同态 $Q_3\to Q_2$，求原点处的核模及其支撑，说明核层是否相干。

</div>

<div data-mb-exercise="ch166-ex05">

**练习 166.5。** 设 $E$ 为有限秩全纯向量丛，$s$ 为一个全纯截面。从层同态 $\mathcal O_X\to\mathcal O(E)$、$f\mapsto fs$ 出发，证明切出像层后所得商层是相干层；若 $s$ 处处不为零，说明此商层局部自由。

</div>

[本章习题解答](SOLUTIONS.md#第一百六十六章)
