# 习题解答

## 第一章　把一段路径写成张量序列

<div data-mb-solution="sig-sol-01-01" data-mb-for="sig-01-01">

**1.1　同一条线段的三阶读数。** 写 $a=(2,-1)$。由直线指数，$S_3=a^{\otimes3}/6$，所以三个字各读取两次第一个坐标和一次第二个坐标，得到

$$
I_{112}=I_{121}=I_{211}=\frac{2\cdot2\cdot(-1)}6=-\frac23 .
$$

其张量范数为 $\|a\|^3/6=5\sqrt5/6$。整体平移在定义中不改变导数。对另一段非零时长 $\tau$ 上的仿射运动，导数为 $a/\tau$，三阶有序单纯形体积为 $\tau^3/6$。解中的时间因子互相抵消，结果仍为 $a^{\otimes3}/6$。

</div>

<div data-mb-solution="sig-sol-01-02" data-mb-for="sig-01-02">

**1.2　长度有上界，签名可以更小。** 两段速度的绝对值都是 $1$，分别走一单位时间，故 $L_{0,2}=2$。此处每个张量层是一维的。总签名由 $\exp_\otimes(1)\star\exp_\otimes(-1)$ 给出，第 $m$ 阶等于

$$
\sum_{j=0}^m\frac{(-1)^{m-j}}{j!(m-j)!}
=\frac1{m!}\sum_{j=0}^m\binom mj(-1)^{m-j}.
$$

二项式定理给出正阶全为零，零阶为 $1$。长度上界在 $m\ge1$ 时是 $2^m/m!$，严格大于这个例子里的实际范数 $0$。两段方向相反导致相消，长度只累积各段走过的路程。

</div>

<div data-mb-solution="sig-sol-01-03" data-mb-for="sig-01-03">

**1.3　用字的切法读三阶。** 水平段只可能给全由 $1$ 组成的非空字贡献，竖直段只可能给全由 $2$ 组成的非空字贡献。先水平后竖直时，只有切法 $1\,|\,22$ 能给 $I_{122}$ 贡献，其值为 $2\cdot(3^2/2!)=9$。其余 $221,121,212$ 都无法写成先一串 $1$ 再一串 $2$，因此各为零。

先竖直后水平时，只由切法 $22\,|\,1$ 得到 $I_{221}=(3^2/2!)\cdot2=9$，其余三个字都为零。含有 $121$ 或 $212$ 的方向序列需要再次使用已经走完的一段，在两种段序中都没有合适的切点。

</div>

<div data-mb-solution="sig-sol-01-04" data-mb-for="sig-01-04">

**1.4　什么时候交换两段仍给同一签名。** 两个二阶分量之差为 $a\otimes b-b\otimes a$。若 $a=0$，两向量线性相关。若 $a\ne0$ 且二阶分量相同，取线性泛函 $\ell$ 使 $\ell(a)=1$，对张量相等式应用 $\ell\otimes\mathrm{Id}$，得到 $b=\ell(b)a$。反向若两向量线性相关，二阶差为零。

若至少一个向量非零，取同一单位方向 $e$，写 $a=\alpha e,b=\beta e$。第 $m$ 阶的共同值为

$$
\left(\sum_{j=0}^m\frac{\alpha^j\beta^{m-j}}{j!(m-j)!}\right)e^{\otimes m}
=\frac{(\alpha+\beta)^m}{m!}e^{\otimes m},
$$

交换 $\alpha,\beta$ 后不变。这是 $\exp_\otimes(a+b)$。若两者都为零，二段都给单位元，结果仍成立。

</div>

<div data-mb-solution="sig-sol-01-05" data-mb-for="sig-01-05">

**1.5　一个闭合三角形。** 令 $a=e_1,b=e_2,c=-a-b$。一阶相加得零。Chen 乘积中的二阶分量由各段自身的二阶和有序的跨段乘积组成：

$$
\begin{aligned}
S_2
&=\tfrac12(a\otimes a+b\otimes b+c\otimes c)
+a\otimes b+a\otimes c+b\otimes c\\
&=\tfrac12(a\otimes b-b\otimes a).
\end{aligned}
$$

因此 $I_{12}=1/2$、$I_{21}=-1/2$。恒定路径的正阶全部为零。两条路径有相同的零阶和一阶，在二阶即能区分。

</div>

## 第二章　交织、换时钟与原路回走

<div data-mb-solution="sig-sol-02-01" data-mb-for="sig-02-01">

**2.1　重复字母的交织系数。** 在 $I_{11}I_1$ 中，长字可占 $\{1,2\},\{1,3\},\{2,3\}$ 三种槽位。三个结果全为 $111$，故乘积为 $3I_{111}$。对 $I_{12}I_1$ 用同样三个槽位，依次得到 $121,112,112$，因此 $I_{12}I_1=I_{121}+2I_{112}$。

第一式中三个不同的顺序区域产生同一个字。第二式中两个 $112$ 来自单字 $1$ 与长字开头的 $1$ 对调，而保留了长字自身的顺序。

</div>

<div data-mb-solution="sig-sol-02-02" data-mb-for="sig-02-02">

**2.2　把面积表达式放回基点。** 由二阶递推，

$$
\tfrac12(I_{12}-I_{21})
=\tfrac12\int_s^t
\bigl((X^1_u-X^1_s)\,\mathrm dX^2_u-(X^2_u-X^2_s)\,\mathrm dX^1_u\bigr).
$$

把基点常数展开，记 $v=X_t-X_s$。这个式子减去题中的非中心化积分后，差为 $-\tfrac12(X_s^1 v^2-X_s^2 v^1)$。对闭环 $v=0$，二者相等。对开放路径，中心化公式仍在整体平移下保持，因为其中只出现增量以及路径的微分。

</div>

<div data-mb-solution="sig-sol-02-03" data-mb-for="sig-02-03">

**2.3　在折点停一段时间。** 在 $r=1/4$，$X_r=(1/2,0)$，而 $X_{\theta(r)}=X_{1/2}=(1,0)$，所以定时位置读数不同。原路径有一段单位横向位移，再有一段单位纵向位移。按 1.3 节的两段拼接公式，$I_{12}=1$、$I_{21}=0$。

$\theta$ 连续、非减、满射且分段 $C^1$，所以定理 2.2 给出全阶签名一致，$X\circ\theta$ 也有上述二阶读数。在折线乘积中，新增的常值段正好贡献单位因子。

</div>

<div data-mb-solution="sig-sol-02-04" data-mb-for="sig-02-04">

**2.4　把逆元写到三阶。** 记倒行的前三阶为 $v',A',B'$。由 $S(X)\star S(\overleftarrow X)=\mathbf1$，分别在三个正阶上读出

$$
v+v'=0,\qquad
A+v\otimes v'+A'=0,\qquad
B+A\otimes v'+v\otimes A'+B'=0 .
$$

逐项代回得到

$$
v'=-v,\qquad A'=v\otimes v-A,\qquad
B'=-B+A\otimes v+v\otimes A-v^{\otimes3}.
$$

槽位反排公式在二阶给出 $A'=\tau A$。由交织恒等式，$A+\tau A=v\otimes v$，所以二阶的两个表达相同。

</div>

<div data-mb-solution="sig-sol-02-05" data-mb-for="sig-02-05">

**2.5　插入一次竖直往返。** 将原水平线分成两次单位位移 $e_1$。插入在它们之间的往返先走 $2e_2$ 再沿原路返回，由命题 2.3 签名是 $\mathbf1$。因此插入后的签名为

$$
\exp_\otimes(e_1)\star\mathbf1\star\exp_\otimes(e_1)
=\exp_\otimes(e_1)\star\exp_\otimes(e_1).
$$

右侧是原来水平直线在中点切开时的 Chen 乘积，所以全阶相同。两条轨迹的最大第二坐标分别为 $0$ 和 $2$，这是可以区分的几何读数。

</div>
