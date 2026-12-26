# 习题解答

## 第一章　几何递推与周长界

<div data-mb-solution="amh-01-square-and-octagon-answer" data-mb-for="amh-01-square-and-octagon">

**1.1。** 正四边形的半周长分别为 $4\sin(\pi/4)=2\sqrt2$ 与 $4\tan(\pi/4)=4$。加倍后
$$
 U_8=\frac{2(2\sqrt2)4}{2\sqrt2+4}
 =8(\sqrt2-1),\qquad
 L_8^2=L_4U_8=16(2-\sqrt2).
$$
新内界为 $4\sqrt{2-\sqrt2}$，取正根是因为它表示长度之和。两数确实比原先的区间更靠近。

</div>

<div data-mb-solution="amh-01-twelve-cotangent-answer" data-mb-for="amh-01-twelve-cotangent">

**1.2。** $c_6=\sqrt3,s_6=2$，故角平分给
$$
 c_{12}=\sqrt3+2,\quad
 s_{12}^2=1+c_{12}^2=8+4\sqrt3,\quad
 U_{12}=\frac{12}{2+\sqrt3}=12(2-\sqrt3).
$$
另外 $L_6=3$、$U_6=2\sqrt3$，代入周长递推得到
$$
 \frac{2L_6U_6}{L_6+U_6}
 =\frac{12\sqrt3}{3+2\sqrt3}=\frac{12}{2+\sqrt3}.
$$
这说明两个递推实质上是同一个角平分关系的不同坐标表达。

</div>

<div data-mb-solution="amh-01-order-cotangent-answer" data-mb-for="amh-01-order-cotangent">

**1.3。** 由 $0<a<c_n<b$，平方、加一和取正根均保持严格顺序，于是
$$
 \sqrt{1+a^2}<\sqrt{1+c_n^2}<\sqrt{1+b^2}.
$$
将原不等式与此式相加，再利用命题 1.2，即得所需的 $c_{2n}$ 界。因为 $U_{2n}=2n/c_{2n}$，取正数倒数会严格反转次序。因此 $2n/(a+\sqrt{1+a^2})$ 是外接周长比的上界；使用右侧大分母反会变为外接周长比的下界，不能依此宣称圆周率比它小。

</div>

<div data-mb-solution="amh-01-circle-area-answer" data-mb-for="amh-01-circle-area">

**1.4。** 内接多边形由 $n$ 个底为 $2\sin\theta$、高为 $\cos\theta$ 的三角形组成，其中 $\theta=\pi/n$，故面积为 $n\sin\theta\cos\theta=L_n\cos\theta$。外接多边形的三角形底为 $2\tan\theta$、高为 $1$，故面积为 $U_n$。圆包含内接多边形而包含于外接多边形，单位圆面积于是夹在这两个数之间。由定理 1.3，沿加倍边数序列有 $L_n,U_n\to\pi$，又有 $\cos\theta\to1$，故夹逼得到单位圆面积 $\pi$。比例缩放后半径 $R$ 的圆的面积为 $\pi R^2$，与圆周长乘半径的一半相等。

</div>

<div data-mb-solution="amh-01-convergence-width-answer" data-mb-for="amh-01-convergence-width">

**1.5。** $3<(7/4)^2=49/16$，故 $\sqrt3<7/4$。最初的宽度 $w_6=2\sqrt3-3<1/2$。连续六次应用定理 1.3 的严格界 $w_{2n}<w_n/2$ 后，
$$
 w_{6\cdot2^6}<2^{-6}\cdot\frac12=\frac1{128}<\frac1{100}.
$$
这是保守的充分估计，没有使用圆周率的小数值，也没有宣称六次是达到该宽度所需的最少次数。

</div>

## 第二章　有理数证书的验算

<div data-mb-solution="amh-02-initial-bracket-answer" data-mb-for="amh-02-initial-bracket">

**2.1。** $153^2=23409$、$265^2=70225$，差 $3\cdot23409-70225=2>0$。另一侧 $780^2=608400$、$1351^2=1825201$，差 $1825201-3\cdot608400=1>0$。正数平方严格单调，故两个分数按所需次序夹住 $\sqrt3$。其宽度为
$$
 \frac{1351}{780}-\frac{265}{153}
 =\frac{1351\cdot153-265\cdot780}{119340}
 =\frac1{39780}.
$$
其中分子差可直接算 $1351\cdot153-265\cdot780=3$；宽度约束的是 $\sqrt3$，而不是圆周率。要得到后者的界，还须把它用于正多边形的递推及周长比较。

</div>

<div data-mb-solution="amh-02-lower-square-margin-answer" data-mb-for="amh-02-lower-square-margin">

**2.2。** 两数分别为 $4568/1224$ 及 $4729/1224$，于是
$$
 1+l_{12}^2-m_{12}^2
 =\frac{1224^2+4568^2-4729^2}{1224^2}
 =\frac{1359}{1498176}
 =\frac{151}{166464}>0.
$$
因此 $m_{12}<\sqrt{1+l_{12}^2}$。又因 $l_{12}<c_{12}$，可得 $m_{12}<s_{12}$，这正是外接路线所需的较小方向。

</div>

<div data-mb-solution="amh-02-change-denominator-answer" data-mb-for="amh-02-change-denominator">

**2.3。** 分子为 $5924+3/4=23699/4$，故该分数为 $23699/3120=1823/240$（$23699=13\cdot1823$）。用共同分母 $2640$ 后，$u_{24}=20053/2640$、$v_{24}=20227/2640$。因此
$$
 1+u_{24}^2-v_{24}^2
 =\frac{2640^2+20053^2-20227^2}{2640^2}
 =-\frac{39120}{6969600}
 =-\frac{163}{29040}<0 .
$$
这给出较大的 $v_{24}$，因为 $v_{24}>\sqrt{1+u_{24}^2}>\sqrt{1+c_{24}^2}$。换分母没有引入舍入误差，真正的不等式出现在选择平方根的有理上界时。

</div>

<div data-mb-solution="amh-02-final-bracket-answer" data-mb-for="amh-02-final-bracket">

**2.4。** 外层区间宽度为 $(22\cdot71-223\cdot7)/(7\cdot71)=1/497$。内层区间宽度则为
$$
 \frac{29376}{9347}-\frac{25344}{8069}
 =\frac{29376\cdot8069-25344\cdot9347}{9347\cdot8069}
 =\frac{144576}{75420943}.
$$
两跨层的严格比较已在定理 2.2 证明，所以内层区间真包含于外层，必然更窄；也可直接检验 $497\cdot144576=71854272<75420943$。外层区间另外给出双向位置保证 $0<22/7-\pi<1/497$，即该近似偏大，且绝对误差严格小于这个有理上界。

</div>

<div data-mb-solution="amh-02-outward-rounding-answer" data-mb-for="amh-02-outward-rounding">

**2.5。** $3\cdot1000^2-1732^2=176>0$、$1733^2-3\cdot1000^2=3289>0$，故两个给定分数分别是 $\sqrt3$ 的上下界。加上 $s_6=2$ 后有
$$
 \frac{3732}{1000}<c_{12}<\frac{3733}{1000}.
$$
再核对两个整数平方差：
$$
 1000^2+3732^2-3863^2=5055>0,\qquad
 3865^2-(1000^2+3733^2)=2936>0.
$$
这严格证明 $3863/1000<s_{12}<3865/1000$。于是直接利用命题 1.2 得
$$
 \frac{12000}{3865}<L_{12}<\pi<U_{12}<\frac{12000}{3732}.
$$
分母 $1000$ 由现代练习主动选择；上、下取值的方向由整数平方决定，不是在主张阿基米德必须用十进制定点舍入实施了这些计算。

</div>
