# 习题解答

## 第一章　概率开平方以后，距离怎样计算

<div data-mb-solution="information-geometry-01-01-answer" data-mb-for="information-geometry-01-01">

**解 1.1。** 第一、第二坐标各给出 $1/(1/3)=3$，第三个坐标没有贡献，因此 $g_p(u,u)=6$。当 $|t|<1/3$ 时，相对熵为
$$
-\tfrac13\log(1+3t)-\tfrac13\log(1-3t)=-\tfrac13\log(1-9t^2).
$$
当 $t$ 趋于零时，其二阶项为 $3t^2$，与 $t^2g_p(u,u)/2$ 一致。这里三阶项也为零，因为精确表达式是 $t$ 的偶函数。

</div>

<div data-mb-solution="information-geometry-01-02-answer" data-mb-for="information-geometry-01-02">

**解 1.2。** 两个参数的平方根分别为 $1/2$、$\sqrt3/2$，对应反正弦为 $\pi/6$、$\pi/3$。因此 Fisher 距离是 $2(\pi/3-\pi/6)=\pi/3$。半距离的余弦为 $\sqrt3/2$，所以 Hellinger 距离的平方为 $1-\sqrt3/2$。也可展开定义中的两个平方根差，得到相同结果。

</div>

<div data-mb-solution="information-geometry-01-03-answer" data-mb-for="information-geometry-01-03">

**解 1.3。** 令 $a=\sqrt p,b=\sqrt q$，记 $A=a^\top b=\sqrt2/2+1/4$。式（1.2）证明中选取的球面路径在一半时刻的两个系数相等，所以球面中点为 $(a+b)/\|a+b\|=(a+b)/\sqrt{2+2A}$。逐坐标平方得到概率中点
$$
\frac{((1/\sqrt2+1/2)^2,(1/\sqrt2+1/2)^2,1)}{2+2A}.
$$
由于 $a,b$ 是两个不同的单位向量，$A<1$。因此这个中点的第三坐标 $1/(2+2A)$ 严格大于概率算术中点的第三坐标 $1/4$。尽管两端的第三坐标相等，沿 Fisher 最短路径该坐标仍在中途改变。

</div>

<div data-mb-solution="information-geometry-01-04-answer" data-mb-for="information-geometry-01-04">

**解 1.4。** 写 $p=(1-s,s)$。若 $\eta$ 以单位速度变化，则 $s'=s(1-s)$，概率速度是 $s'(-1,1)$。由 Fisher 内积的双线性，速度的平方为 $(s')^2/[s(1-s)]=s(1-s)$。同一条概率路径用 $s$ 作参数时，速度因换元而乘上 $1/s'$。因此速度的平方乘上 $(1/s')^2$，恢复 $1/[s(1-s)]$。

参数 $\eta=0$ 对应 $s=1/2$，随着 $\eta\to+\infty$，$s$ 单调趋于 $1$。由第一章的圆弧坐标，整条路径长为 $2(\arcsin1-\arcsin(1/\sqrt2))=\pi/2$。

</div>

<div data-mb-solution="information-geometry-01-05-answer" data-mb-for="information-geometry-01-05">

**解 1.5。** 每个 $p^{(n)}$ 的各坐标至少是 $1/(mn)>0$，且 $p^{(n)}\to u$ 按坐标成立。因平方根、有限和与反余弦连续，式（1.2）给出 $d_F(p^{(n)},p^{(k)})\to2\arccos\bigl(\sum_i u_i\bigr)=0$ 当 $n,k\to\infty$。若它收敛到某个正概率律 $q$，同一公式会给 $\sum_i\sqrt{u_iq_i}=1$。两个单位平方根向量的内积为一意味它们相等，于是 $q=u$，与 $u$ 位于边界矛盾。

式（1.2）右侧对闭单纯形中的两个变量都连续，而且在任意概率向量上有 $0\le\sum_i\sqrt{p_iq_i}\le1$。在正单纯形里，把相邻的两段曲线依次拼接，所得长度等于两段长度之和，因此曲线长度的下确界满足三角不等式。用正概率向量分别逼近两个或三个边界向量，连续取极限便保留对称性和三角不等式。距离为零仍要求两个单位平方根向量相等，所以这个连续延伸确实给闭单纯形一个距离。

</div>

## 第二章　怎样把一份概率律投影到指数族

<div data-mb-solution="information-geometry-02-01-answer" data-mb-for="information-geometry-02-01">

**解 2.1。** 参数 $0$ 给每个状态概率 $1/3$。因此均值为 $(0+1+2)/3=1$，信息为方差 $(0+1+4)/3-1^2=2/3$。目标 $q$ 的矩是 $0/2+2/2=1$，也在凸包 $[0,2]$ 的内部。定理 2.2 说明投影参数唯一且矩相同，因而为 $0$。此时两个有正目标质量的状态各给出相对熵项 $(1/2)\log((1/2)/(1/3))$，合为 $\log(3/2)$。

</div>

<div data-mb-solution="information-geometry-02-02-answer" data-mb-for="information-geometry-02-02">

**解 2.2。** 令 $b=\eta_1+2\eta_2$。指数项为 $e^{bi}$，整个概率律只依赖于 $b$。反过来，$p_\eta(1)/p_\eta(0)=e^b$，所以概率律相同就要求 $b$ 相同。故全部保持律的参数改动满足 $\Delta\eta_1+2\Delta\eta_2=0$。

若 $I$ 表示单参数 $b$ 下的状态号，特征向量为 $I(1,2)^\top$。其协方差矩阵即信息矩阵
$$
\operatorname{Var}_b(I)\begin{pmatrix}1&2\\2&4\end{pmatrix}.
$$
对有限 $b$，$I$ 的所有三个取值都有正概率，所以方差严格正，矩阵秩为一。零空间就是前面求出的保持分布的方向。

</div>

<div data-mb-solution="information-geometry-02-03-answer" data-mb-for="information-geometry-02-03">

**解 2.3。** 两个自然参数分别为 $0,\log3$，配分函数为 $A(\eta)=\log(1+e^\eta)$。在这两点的导数分别为 $1/2,3/4$。用式（2.1）两次，得到
$$
D(p\|q)=\log4-\log2-\tfrac12\log3=\tfrac12\log(4/3),\qquad
D(q\|p)=\log2-\log4+\tfrac34\log3=\tfrac34\log3-\log2.
$$
前者减后者等于 $\tfrac14\log(256/243)>0$，所以交换参数后相对熵改变。

</div>

<div data-mb-solution="information-geometry-02-04-answer" data-mb-for="information-geometry-02-04">

**解 2.4。** 目标边缘成功概率分别为 $3/4,1/2$，对应两个自然参数为 $\log3,0$。矩在正方形内部，故定理 2.2 给出唯一投影。两个边缘相乘，得到拟合概率 $(1/8,1/8,3/8,3/8)$。从目标三处非零概率计算，得到
$$
D(q\|p_{\eta_*})=\tfrac14\log2+\tfrac14\log(2/3)+\tfrac12\log(4/3)=\tfrac34\log(4/3).
$$
令 $p_{\mathrm{unif}}$ 为四格均匀律。直接计算得 $D(q\|p_{\mathrm{unif}})=\tfrac12\log2$。另外，拟合表的前两项与均匀表的比值都是 $1/2$，后两项都是 $3/2$，所以
$$
D(p_{\eta_*}\|p_{\mathrm{unif}})=\tfrac14\log(1/2)+\tfrac34\log(3/2)=\tfrac34\log3-\log2.
$$
这个量与最小相对熵相加恰为 $\tfrac12\log2$，验证了式（2.3）。

</div>

<div data-mb-solution="information-geometry-02-05-answer" data-mb-for="information-geometry-02-05">

**解 2.5。** 目标在状态 $0$ 处的概率为一，所以相对熵为 $\log(1/p_\eta(0))=\log(1+e^\eta+e^{2\eta})$。任何有限 $\eta$ 都使括号内严格大于 $1$，故相对熵严格为正。但令 $\eta\to-\infty$，这个值趋于零，故下确界为零且没有有限参数达到它。目标矩为 $0$，是凸包 $[0,2]$ 的左边界。有限参数的概率律在状态 $1,2$ 上都有正质量，不能匹配这个边界矩。

</div>
