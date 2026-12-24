# 第四十九章　A₂ 型 Nichols 代数：三次量子 Serre 关系与三个正规基方向

第二十五章的量子线性空间要求两个混合编织系数的乘积为一，因此两个生成元交叉产生的二次关系为编织本原元。若此条件改变，二次混合元通常不再是本原元，不能直接去掉。A₂ 型对角编织给出了最基本的非线性例子：混合元成为一个真正的新基方向，但再与原始生成元交换所产生的两个三次元却是本原元。本章从余乘逐项消去证明量子 Serre 关系，建立三个方向的 PBW 正规基，最后借助编织偏导证明在非单位根情形没有额外的 Nichols 关系。

## 49.1 对角编织及混合根元

固定特征零的域 $k$、$q\in k^\times$，并假设 $q$ 不是单位根。令 $V=kx\oplus ky$，赋予双次数 $\deg x=(1,0)$、$\deg y=(0,1)$。对双次数 $\alpha=(a,b),\beta=(c,d)$ 定义双乘法因子
$$
 \chi(\alpha,\beta)=q^{ac-bc+bd}.
$$
我们为分次向量空间采用编织 $c(u\otimes v)=\chi(\deg u,\deg v)v\otimes u$（齐次元素），具体的生成元参数是
$$
 \chi(x,x)=\chi(y,y)=q,\quad
 \chi(x,y)=1,\quad\chi(y,x)=q^{-1}.
 \tag{49.1}
$$
这里简记 $\chi(u,v)=\chi(\deg u,\deg v)$。双乘法性保证交换邻近因子的编织满足辫关系，因为三因子两种交换顺序产生同一组三个标量因子。也可把该结构实现为交换群 $\mathbb Z^2$ 分次、通过特征标作用的 Yetter–Drinfeld 向量空间。

令 $T=T(V)$ 为自由张量代数，在编织张量平方上采取乘法
$$
 (a\otimes b)(c\otimes d)=\chi(b,c)ac\otimes bd.
$$
定义 $x,y$ 为编织本原元，即 $\Delta x=x\otimes1+1\otimes x$、$\Delta y=y\otimes1+1\otimes y$，再把 $\Delta$ 延拓为到编织张量平方的代数映射。这个复合乘法由双乘法性保持结合，余结合性在生成元上显然且两边均为代数映射；正次数余单位为零。按总次数分次是连通双代数，利用前面章节的逐次卷积逆得到反极。

定义混合根元
$$
 z=xy-yx,\qquad \deg z=(1,1).
$$
直接展开
$$
 \Delta(xy)=xy\otimes1+1\otimes xy+x\otimes y+y\otimes x,
$$
而
$$
 \Delta(yx)=yx\otimes1+1\otimes yx+y\otimes x+q^{-1}x\otimes y.
$$
记 $s=1-q^{-1}\ne0$，相减得到
$$
 \boxed{\Delta z=z\otimes1+1\otimes z+s x\otimes y.}
 \tag{49.2}
$$
所以 $z$ 不是编织本原元。其度量参数由双乘法计算得到
$$
 \chi(x,z)=q,\quad\chi(z,x)=1,\quad
 \chi(z,y)=q,\quad\chi(y,z)=1,\quad\chi(z,z)=q.
 \tag{49.3}
$$
这些数值决定下一节的三次关系。

## 49.2 三次 Serre 元的本原性

定义
$$
 r_x=xz-qzx,\qquad r_y=zy-qyz.
 \tag{49.4}
$$
将 $z=xy-yx$ 代入，分别得到
$$
 r_x=x^2y-(1+q)xyx+qy x^2,qquad
 r_y=xy^2-(1+q)yxy+qy^2x.
$$
这就是所选非对称编织参数下的两个量子 Serre 元。

**命题。** $r_x,r_y$ 都是自由编织 Hopf 代数 $T$ 中的本原元。

**证明。** 首先展开 $\Delta x\,\Delta z$ 与 $\Delta z\,\Delta x$。利用 (49.2)、(49.3)，省略两端的本原型项后得到中间项
$$
 \begin{aligned}
 \widetilde\Delta(xz)
 &=x\otimes z+q z\otimes x+s x^2\otimes y+s qx\otimes xy,\\
 \widetilde\Delta(zx)
 &=z\otimes x+x\otimes z+s q^{-1}x^2\otimes y+s x\otimes yx.
 \end{aligned}
$$
因此 $\widetilde\Delta(r_x)$ 中 $z\otimes x$ 与 $x^2\otimes y$ 的系数直接相消，剩余为
$$
 (1-q)x\otimes z+s q x\otimes(xy-yx)
 =(1-q+s q)x\otimes z=0
$$
因为 $s q=q-1$。这证明第一个元本原。

另一个方向同样可逐项核对：
$$
 \begin{aligned}
 \widetilde\Delta(zy)
 &=z\otimes y+q y\otimes z+s qxy\otimes y+s x\otimes y^2,\\
 \widetilde\Delta(yz)
 &=y\otimes z+z\otimes y+s yx\otimes y+s q^{-1}x\otimes y^2 .
 \end{aligned}
$$
相减 $\widetilde\Delta(zy)-q\widetilde\Delta(yz)$ 后，$y\otimes z$、$x\otimes y^2$ 相消，剩余 $(1-q+s q)z\otimes y=0$。故第二个元也本原。证毕。

两个 Serre 元分别双次数 $(2,1)$、$(1,2)$，由它们生成的双边理想保持分次。编织张量平方中 $I\otimes T+T\otimes I$ 是双边理想（交叉只乘一个标量且 $I$ 是分次理想），并包含两生成元的余乘，故包含全部 $\Delta I$。余单位消去该理想，得到连通分次编织双代数商
$$
 R=T/(r_x,r_y).
$$
连通分次给出反极；商映射通过卷积逆的唯一性保持反极。因此 $R$ 是编织 Hopf 代数且仍包含次数一的 $x,y$。

## 49.3 三个方向的 PBW 正规基

将 $z$ 作为一个新字母，利用 $z=xy-yx$ 可将上述商等价地写成三生成元代数
$$
 R=k\langle x,z,y\rangle/
 (zx-q^{-1}xz,\ yz-q^{-1}zy,\ yx-xy+z).
 \tag{49.5}
$$
两种表示之间的映射互逆：在两生成元表示中以 $xy-yx$ 代替 $z$，关系由 Serre 元给出；在三生成元表示中 $yx=xy-z$ 反过来强制 $z=xy-yx$，故增加字母并没有扩大代数。

**定理。** $R$ 的 $k$ 线性基为
$$
 \boxed{\{x^a z^b y^c:a,b,c\in\mathbb Z_{\ge0}\}.}
 \tag{49.6}
$$

**证明。** 令字母顺序为 $x<z<y$，采用以下三个局部替换：
$$
 zx\rightsquigarrow q^{-1}xz,\quad
 yz\rightsquigarrow q^{-1}zy,\quad
 yx\rightsquigarrow xy-z.
$$
以字长优先、逆序对数次之的字典序作为良基度量。每个同字长交换都严格减少逆序对数，$yx$ 替换中的 $-z$ 项严格减少字长。因此任意字反复化简只能产生有限条递减路径，且最终展开成有序单项式的有限线性组合。为证明终点唯一，检查所有相邻替换可能的重叠。两段不相交时，依次执行两替换所得线性展开相同；相交时必须有三个字母构成相邻两处逆序，而三个不同字母的唯一这样的字为 $yzx$。计算两条路线：
$$
 \begin{aligned}
 (yz)x&\rightsquigarrow q^{-1}zyx
 \rightsquigarrow q^{-1}zx y-q^{-1}z^2
 \rightsquigarrow q^{-2}xzy-q^{-1}z^2,\\
 y(zx)&\rightsquigarrow q^{-1}yxz
 \rightsquigarrow q^{-1}xyz-q^{-1}z^2
 \rightsquigarrow q^{-2}xzy-q^{-1}z^2.
 \end{aligned}
$$
二者相同。对度量作归纳：若一个字有两个不同的第一步化简，以上不相交或唯一重叠的检查给出一个可以从两边进一步达到的共同线性展开；其中每个字都比原字度量更小，由归纳假设这些低度量字的全部继续化简终点唯一，所以原来的两条路线也给出相同的正规展开。底部情形是已排序的字，不需化简。因而每个字有唯一正规展开。

正规展开的线性映射在任何上下文中都将三条定义关系送为零：用一次允许替换就把关系两端送入相同的正规展开，且前后连接任意字仍是允许的局部替换。因此定义关系生成的整个双边理想都在核中。与此同时正规字的正规展开就是它自身，故任何非平凡正规字线性组合不可能属于理想。这证明有序单项式线性独立，结合张成即得基。证毕。

按双次数，$x,z,y$ 的次数分别为 $(1,0),(1,1),(0,1)$，所以双次数 Hilbert 级数为
$$
 H_R(u,v)=\frac1{(1-u)(1-uv)(1-v)}.
$$
总次数级数则为 $1/((1-t)^2(1-t^2))$。第三因子不是额外次数一生成元，而是由混合差值构造的次数二基方向。

## 49.4 从右槽次数一读出的编织偏导

对齐次 $r\in R$，将 $\Delta r$ 中右槽总次数恰为一的部分写为
$$
 D_x(r)\otimes x+D_y(r)\otimes y,
$$
定义由此得到的线性映射 $D_x,D_y$。当 $r$ 为常数时两者为零。从余乘的编织乘法直接可得对齐次 $a,b\in R$
$$
 D_i(ab)=aD_i(b)+\chi(i,b)D_i(a)b,\qquad i=x,y.
 \tag{49.7}
$$
因为右槽总次数一的贡献只能来自一个因子右槽次数一且另一个右槽零，跨过左槽时乘相应编织因子。由 (49.2) 有
$$
 D_x(x)=1,\ D_x(z)=D_x(y)=0,\qquad
 D_y(y)=1,\ D_y(x)=0,\ D_y(z)=s x.
$$
记 $[a]_q=1+q+\cdots+q^{a-1}$（$a=0$ 时为零）。利用 (49.7) 和正规关系 $zx=q^{-1}xz$，计算
$$
 \begin{aligned}
 D_x(x^a z^b y^c)
   &=q^b[a]_q x^{a-1}z^b y^c,\\
 D_y(x^a z^b y^c)
   &=[c]_q x^a z^b y^{c-1}
      +s q^c[b]_{q^{-1}}x^{a+1}z^{b-1}y^c.
 \tag{49.8}
 \end{aligned}
$$
指数负的项按其系数为零而省略。为核对第二式，先看 $D_y(z^b)$：$\chi(y,z)=1$，所以其递归和为 $s\sum_{i=0}^{b-1}z^ixz^{b-1-i}$；换序 $z^i x=q^{-i}xz^i$ 后得到 $s[b]_{q^{-1}}xz^{b-1}$。再乘 $y^c$，第二项有系数 $\chi(y,y^c)=q^c$，第一项来自 $D_y(y^c)=[c]_q y^{c-1}$。第一式类似，$D_x(x^a)=[a]_q x^{a-1}$ 且 $\chi(x,z^by^c)=q^b$。

## 49.5 非单位根时没有遗漏的 Nichols 关系

**定理。** 在 $q$ 非单位根的条件下，$R$ 的编织本原空间恰为 $kx\oplus ky$，因此 $R$ 是此对角编织的 Nichols 代数。

**证明。** 先分析两个偏导的共同核。由 $q$ 非单位根，对所有正整数 $a>0$，$[a]_q\ne0$，因为 $(1-q)[a]_q=1-q^a\ne0$；同样 $[b]_{q^{-1}}\ne0$ 对 $b>0$ 成立。对任意正规基的有限线性组合，$D_x$ 根据第一式把每个 $a>0$ 的基元送至系数非零且彼此不同的正规基元，而 $a=0$ 的项被消去。因此 $D_x(r)=0$ 迫使 $r$ 的展开只含 $z^by^c$ 项。

在这样的元素上，$D_y$ 的第二式第一项没有 $x$，第二项恰有一个 $x$，两个类型没有重合。在第一类型里不同 $(b,c)$ 中 $c>0$ 的变换结果互不相同，故必须没有 $c>0$ 项；在第二类型里不同 $(b,c)$ 中 $b>0$ 的结果也互不相同，且 $s\ne0,[b]_{q^{-1}}\ne0$，因此没有 $b>0$ 项。故共同核是常数空间 $k$。

任意总次数至少二的编织本原元没有右槽次数一的约化余乘，因此被两个偏导同时消去；共同核结论排除非零这样的元。次数零的本原元只能为零，而次数一的全部 $V$ 都是本原元。因此本原空间恰为 $V$。

按 Nichols 代数的定义，它是自由编织 Hopf 代数 $T(V)$ 对完全落于次数至少二的最大齐次编织 Hopf 理想的商。若 $R$ 中还能商去非零这样的理想，取其中最低非零次数 $d\ge2$ 的非零齐次元。其约化余乘的两个槽次数均小于 $d$，但余理想性要求其中至少有一槽落入该理想；由于这些低次数上理想为零，约化余乘必须为零，得到次数至少二的本原元，矛盾。因此任何允许的理想在 $R$ 中的像都为零（也可先与 Serre 理想相加再取商），Serre 理想已是最大者。证毕。

## 习题

<div data-mb-exercise="ch49-ex01">

将 $q$ 保持一般，直接计算 $\Delta(xy-u yx)$ 的中间两项系数，并证明当 $q\ne1$ 时无任何 $u\in k$ 使该混合元本原。

</div>

<div data-mb-exercise="ch49-ex02">

使用正规关系将 $yx^2$ 与 $y^2x$ 化成 $x,z,y$ 顺序的正规展开，并比较两者的混合项系数。

</div>

<div data-mb-exercise="ch49-ex03">

利用 (49.8) 求 $D_x(x^2zy)$ 及 $D_y(x^2zy)$ 的正规展开，检查 $D_y$ 的两项来自不同的因子。

</div>

<div data-mb-exercise="ch49-ex04">

求 $R$ 的双次数 $(3,2)$ 的全部 PBW 基元，并由 $H_R(u,v)$ 的相应系数验证基数。

</div>

<div data-mb-exercise="ch49-ex05">

设 $q$ 非单位根。证明任意总次数三元素若同时被 $D_x,D_y$ 消去只能为零，显式列出先由 $D_x$ 排除的基元和再由 $D_y$ 排除的基元。

</div>
