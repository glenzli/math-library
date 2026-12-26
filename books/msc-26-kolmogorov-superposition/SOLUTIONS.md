# 习题解答

## 第一章　怎样让固定的一元内函数分开细盒

<div data-mb-solution="superposition-01-shifted-grid-answer" data-mb-for="superposition-01-shifted-grid">

**1.1　数出第一组的格子。** 此时 $N=5$、$\delta_m=1/40$，第 $1$ 组的中心为 $(k+1/5)/2$，与 $I$ 相交的间隙对应 $k=0,1$，中心分别为 $1/10,3/5$。间隙是 $(3/40,5/40)$ 和 $(23/40,25/40)$。故剩余区间为

$$
[0,3/40],\qquad[5/40,23/40],\qquad[25/40,1].
$$

其长度分别是 $3/40,18/40,15/40$，故最长分支为 $9/20$。点 $1/10$ 位于第一个间隙的中心，未留下。点 $0$ 在第一个闭区间内，留在该组中。

</div>

<div data-mb-solution="superposition-01-corner-coverage-answer" data-mb-for="superposition-01-corner-coverage">

**1.2　边界点的覆盖次数。** $0,1$ 都是第 $0$ 组的间隙中心。不同组的间隙不交，所以 $0,1$ 都留在其余四组，点 $(0,1)$ 落入第 $1,2,3,4$ 组。点 $1/10$ 是第 $1$ 组的间隙中心，所以 $(0,1/10)$ 恰好被第 $2,3,4$ 组三组覆盖。两个坐标各排除一个不同的组，故只余 $5-2=3=n+1$ 组，达到覆盖下界。

</div>

<div data-mb-solution="superposition-01-four-codes-answer" data-mb-for="superposition-01-four-codes">

**1.3　只动一个常值便分开四个盒。** 按两个坐标分支的排列 $(1,1),(1,2),(2,1),(2,2)$ 求和，原值为 $0,2,-2,0$。第一和第四碰撞。把第一坐标第二个值改成 $-1+1/8$，不改其他三个常值，四和变为 $0,2,-15/8,1/8$。四值互异且所用扰动 $1/8<1/4$。

</div>

<div data-mb-solution="superposition-01-stable-separation-answer" data-mb-for="superposition-01-stable-separation">

**1.4　分离可以承受多大的扰动。** 每个盒内的读数是两个坐标内函数的和，因此读数整体的一致变化小于 $2\cdot(1/8)=1/4$。较左读数区间的最高新读数小于 $1+1/4=5/4$，较右读数区间的最低新读数大于 $3/2-1/4=5/4$，故仍然分开。若两个内函数的扰动范数均至多 $1/16$，则读数各自的最大移动为 $1/8$，可保证的间隙为 $3/2-1-2\cdot(1/8)=1/4$。

</div>

<div data-mb-solution="superposition-01-increasing-scales-answer" data-mb-for="superposition-01-increasing-scales">

**1.5　在每个阶段选更细的网格。** 令 $m_0=0$。已知 $m_{j-1}$ 后，取整数 $r_j$ 满足 $r_j>m_{j-1}$ 且 $r_j>1/\epsilon_j$。固定内函数符合定理 1.3，所以存在一个可用尺度 $m_j\ge r_j$。它严格大于上一个尺度，由命题 1.1 盒直径至多 $1/m_j<\epsilon_j$。整个选择只改变尺度，因为定理 1.3 已对同一套内函数保证任意大的可用尺度。

</div>

## 第二章　用一元外函数逐次消去余差

<div data-mb-solution="superposition-02-four-good-groups-answer" data-mb-for="superposition-02-four-good-groups">

**2.1　四组覆盖时的误差。** 四个盒里各用代表值除以 $3$。加上间隙组的读数，得到

$$
\frac{1+9/10+19/20+1}{3}-\frac13=\frac{19}{20}.
$$

所以相对于 $f(x)=1$ 的误差为 $1/20$。引理 2.1 的逐点推导给出的上界为 $(nM+k\eta)/(n+1)=(2+4/10)/3=4/5$。在这里，多出的覆盖和遗漏组各占至多 $1/3$，四个盒内的估计误差合计至多 $4/30$。这个上界使用的是这些量的绝对值，允许它们朝同一方向叠加。

</div>

<div data-mb-solution="superposition-02-outer-extension-answer" data-mb-for="superposition-02-outer-extension">

**2.2　把三个区间的值接起来。** 可以定义

$$
h(t)=\begin{cases}
2,&t\le-1,\\
2-\frac32(t+1),&-1\le t\le1,\\
-1,&1\le t\le2,\\
-1+\frac12(t-2),&2\le t\le4,\\
0,&t\ge4.
\end{cases}
$$

各端点的相邻公式给出同值，因此 $h$ 连续且符合指定值。$h(0)=1/2$，$h(3)=-1/2$。线性插值保持在 $[-1,2]$ 内，且第一段取得 $2$，所以 $\|h\|_\infty=2$。

</div>

<div data-mb-solution="superposition-02-geometric-tail-answer" data-mb-for="superposition-02-geometric-tail">

**2.3　六轮以后的误差与函数级数尾项。** $n=2$ 时 $\theta=5/6$，所以

$$
\|f_6\|_\infty\le3(5/6)^6=\frac{15625}{15552}.
$$

六轮给出 $j=0,\ldots,5$ 的外函数。从 $j=6$ 起，每项范数由 $\theta^j\|f\|_\infty/(n+1)=\theta^j$ 控制，故全实线上

$$
\left\|\sum_{j=6}^\infty h_{q,j}\right\|_\infty
\le\frac{(5/6)^6}{1-5/6}=\frac{15625}{7776}.
$$

</div>

<div data-mb-solution="superposition-02-injectivity-obstruction-answer" data-mb-for="superposition-02-injectivity-obstruction">

**2.4　只检查坐标函数就能检测读数冲突。** 若 $S(x)=S(y)$ 且 $x_p=H_p(S(x))$ 对所有 $p$ 成立，那么 $x_p=y_p$ 对所有 $p$ 成立，故 $x=y$。因此表示全部坐标函数会迫使 $S$ 单射。对 $n\ge2$，选第 2.4 节立方体内圆周，对径点差 $A(\vartheta)=S(x(\vartheta))-S(x(\vartheta+\pi))$ 在 $0$ 与 $\pi$ 的值互为相反数。若其中一个为零已获同读数的两点，否则由连续性在中间获得零点。对径点不同，给出矛盾。

</div>

<div data-mb-solution="superposition-02-three-particular-maps-answer" data-mb-for="superposition-02-three-particular-maps">

**2.5　三个具体读数的能力。** 由平方展开，$xy=\frac12(x+y)^2-\frac12x^2-\frac12y^2$，所以分别配上 $t^2/2,-t^2/2,-t^2/2$ 即可。对第二个目标，令

$$
D_h F(x,y)=F(x+h,y+h)-F(x+h,y)-F(x,y+h)+F(x,y).
$$

若 $F=A(x+y)+B(x)+C(y)$，则 $B,C$ 的项都抵消，而 $D_h F(x,y)=A(x+y+2h)-2A(x+y+h)+A(x+y)$ 只依赖于 $x+y$。对 $F=x^2y$，直接展开得 $D_h F(x,y)=h((x+h)^2-x^2)=2xh^2+h^3$。取 $h=1/4$，起点 $(0,1/2)$ 与 $(1/2,0)$ 的和均为 $1/2$，所有差分点仍在方块内。但对应的差分值分别为 $1/64$、$5/64$，矛盾。故这三个给定的读数无法表示第二个目标。

</div>
