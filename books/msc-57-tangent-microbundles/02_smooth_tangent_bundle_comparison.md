# 从小切向量找回附近的点

在欧氏空间里，从 $x$ 出发沿向量 $v$ 走到 $x+v$。映射 $(x,v)\mapsto(x,x+v)$ 的逆正是坐标差。对一般光滑流形，可以沿测地线走到附近的点，但同一个点可能由多条测地线到达。比较切丛和切微丛，需要找出含整个零截面的一个邻域，使这项对应真正可逆。

## 位移的导数和向量切丛

设 $M$ 是光滑 $n$ 维流形，$TM$ 是它的向量切丛，$\pi:TM\to M$ 为投影，$z:M\to TM$ 为零截面 $x\mapsto 0_x$。一般的实向量丛 $(E,\pi,z)$ 忘掉纤维的线性运算后给出微丛 $(M,E,z,\pi)$，因为任一向量丛局部平凡化都保投影并把零向量送到零。比较的两端是这样得到的 $(M,TM,z,\pi)$ 与前章的 $\tau_\mu M$。

取光滑坐标图 $\varphi,\psi$ 和换图 $h=\psi\circ\varphi^{-1}$。从 $x$ 出发的切向量 $u\in T_xM$ 用 $(a,v)=(\varphi(x),d\varphi_x(u))$ 表示。链式法则给出向量切丛的换图

$$
 (a,v)\longmapsto(h(a),Dh(a)v).
$$

切微丛中同名坐标 $(a,v)$ 记录的是两个点的坐标差。由前章的公式，对每个固定 $a$，当 $v\to 0$ 时有

$$
 h(a+v)-h(a)=Dh(a)v+r_a(v),\qquad
 \lim_{v\to0,\,v\ne0}\frac{\lVert r_a(v)\rVert}{\lVert v\rVert}=0,
$$

这就是 $h$ 在 $a$ 可微的定义。故沿纤维在零处求导，切微丛的换图给出向量切丛的换图。第一章的指数坐标中，这两种位移分别是 $e^a(e^v-1)$ 与 $e^av$。两者的一阶导数一致，但对任何 $v\ne0$ 都有 $e^v>1+v$，可由 $e^v-1-v$ 在零处取严格极小值看出。所以相同的一阶数据仍可给出不同的芽。

## 指数映射给出共同的邻域

**外部输入（黎曼度量与指数映射）。** 每个采用本书流形约定的光滑流形都可选一个光滑黎曼度量 $g$，即各 $T_xM$ 上随 $x$ 光滑变化的正定内积。给定 $g$，从 $x$ 以初速度 $v\in T_xM$ 出发的测地线若定义到时间 $1$，其终点记为 $\exp_x(v)$。这些 $(x,v)$ 构成 $TM$ 中包含零截面的开集 $\mathcal D$，$\exp:\mathcal D\to M$ 光滑，且 $\exp_x(0_x)=x$，$d(\exp_x)_{0_x}=\operatorname{id}_{T_xM}$。最后的导数使用向量空间的自然识别 $T_{0_x}(T_xM)=T_xM$。度量的存在见 Honda 课程讲义命题 37.4。指数映射的开定义域与光滑性见 Petersen 第 5.5 节命题 5.5.1 前一段，纤维导数见命题的第 (1) 项及其证明。本书调用这些局部测地线结果来计算下面的导数。[Honda，*Differential Geometry Course Notes*，命题 37.4](https://www.math.ucla.edu/~honda/math225a/revised%20course%20notes.pdf#page=77) [Petersen，*Riemannian Geometry*，印刷第 156 页](https://www.math.ucla.edu/~petersen/RG.pdf#page=172)

**定理 2.1（光滑切丛比较）。** 给定上述 $M$ 与 $g$，映射

$$
 F:\mathcal D\longrightarrow M\times M,\qquad (x,v)\longmapsto(x,\exp_x(v))
$$

可限制为从 $z(M)$ 的一个开邻域 $W\subset TM$ 到 $\Delta_M(M)$ 的一个开邻域 $V\subset M\times M$ 的微分同胚。它给出 $(M,TM,z,\pi)$ 到 $\tau_\mu M$ 的一个覆盖 $\operatorname{id}_M$ 的同构芽。

**证明。** 在底点 $p$ 附近用同一张图写 $x$、$\exp_x(v)$ 和切向量坐标。在 $0_p$ 处，第一坐标的导数为 $(I\;0)$。第二坐标对底点的导数为 $I$，因为 $\exp_x(0_x)=x$。它对纤维的导数也是 $I$，由外部输入给出。故 $DF_{0_p}$ 在这些坐标中为

$$
 \begin{pmatrix}I&0\\ I&I\end{pmatrix}.
$$

它有逆 $(a,b)\mapsto(a,b-a)$。有限维逆函数定理给出 $0_p$ 的开邻域 $Q_p\subset\mathcal D$，使 $F|_{Q_p}$ 为到开像的微分同胚。

为了把这些局部映射放在同一个邻域上，在 $p$ 附近把坐标标架用 Gram–Schmidt 正交归一，所得光滑标架把每个纤维的 $g$ 范数化成欧氏范数。$Q_p$ 在 $0_p$ 处开，故可取 $p$ 的开邻域 $U_p\subset M$ 和 $r_p>0$，使

$$
 W_p=\{(x,v)\in TM:x\in U_p,\ \lVert v\rVert_{g_x}<r_p\}\subset Q_p.
$$

令 $W=\bigcup_{p\in M}W_p$，它开且包含 $z(M)$。若 $F(x,v)=F(y,w)$，且 $(x,v)\in W_p$、$(y,w)\in W_q$，先由第一坐标得到 $x=y$。若 $r_p\ge r_q$，则 $x\in U_p$ 且 $\lVert w\rVert_{g_x}<r_q\le r_p$，所以两向量都在 $W_p$ 内。由 $F|_{Q_p}$ 的单射性得到 $v=w$。若 $r_p<r_q$，则 $x\in U_q$ 且 $\lVert v\rVert_{g_x}<r_p<r_q$，两向量都在 $W_q$，由 $F|_{Q_q}$ 同样得到 $v=w$。因此 $F|_W$ 单射。

开集 $V=F(W)=\bigcup_pF(W_p)$ 包含整个对角线。每个 $F(W_p)$ 上都有 $F|_{W_p}$ 的光滑逆。在重叠处逆值相同，因为 $F|_W$ 单射，所以这些局部逆给出 $F|_W$ 的光滑逆。最后 $F\circ z=\Delta_M$ 且 $\pi_1\circ F=\pi|_W$，这正是同构代表需要的两个等式。$\square$

证明中，两片相同底点处的开球由半径排序。这个步骤同时允许非紧底空间和不完备度量。比较最终只需要零截面和对角线的一对开邻域。

**例 2.2（圆的角位移）。** 取单位圆 $S^1\subset\mathbb C$，用 $t\in\mathbb R$ 表示 $z$ 处的切向量 $t\mathrm{i}z$，其中 $\mathrm{i}^2=-1$。取圆的弧长度量，参数 $u$ 下的曲线 $z e^{\mathrm{i}tu}$ 在局部角坐标中速度恒为 $t$，故是从 $z$ 以该速度出发的测地线。于是

$$
 (z,t)\longmapsto (z,ze^{\mathrm{i}t}),\qquad |t|<\pi,
$$

给出到 $\{(z,w)\in S^1\times S^1:w\ne-z\}$ 的同胚。反解取 $t=\operatorname{Arg}_{(-\pi,\pi)}(\bar z w)$，即去掉 $-1$ 的单位圆上的唯一角度。它连续，例如可写作 $2\arctan\bigl(\operatorname{Im}(\bar z w)/(1+\operatorname{Re}(\bar z w))\bigr)$。该公式的两个邻域都开，零向量送到对角线。若允许 $t$ 取遍实数，则 $t$ 和 $t+2\pi$ 有同一个像，邻域限制正好排除了这种重合。

## 两个流形的乘积

**命题 2.3。** 两个微丛的乘积以底空间乘积为底、总空间乘积为总空间、截面和投影逐坐标定义。若两秩分别为 $n,m$，乘积的秩为 $n+m$。对拓扑流形 $M,N$，$\tau_\mu(M\times N)$ 与 $\tau_\mu M\times\tau_\mu N$ 在 $M\times N$ 上同构。若 $M,N$ 光滑，$T(M\times N)$ 的纤维 $T_{(x,y)}(M\times N)$ 则由投影的微分与 $T_xM\oplus T_yN$ 作线性识别。

**证明。** 对一对底点分别选两微丛的局部模型，其乘积按底坐标在前、纤维坐标在后的顺序重排，得到 $(U_M\times U_N)\times\mathbb R^{n+m}$ 中含零截面的开集。截面与投影也分别成为零截面与第一投影，故满足定义 1.1。切微丛的同构由

$$
 ((x,y),(x',y'))\longmapsto ((x,x'),(y,y'))
$$

给出。它是坐标重排同胚，起点在重排前后都是 $(x,y)$，而 $x'=x$、$y'=y$ 恰对应两个因子分别落在各自对角线上。对向量切丛，两个投影的微分在乘积坐标里把一个 $\mathbb R^{n+m}$ 向量拆为前 $n$ 个和后 $m$ 个分量，逆是拼接。两式在这些坐标里连续且光滑，并在每一纤维上线性。这就给出覆盖 $\operatorname{id}_{M\times N}$ 的向量丛同构。$\square$

在这些识别下，两个比较映射的乘积也可作为 $M\times N$ 上的比较。若用定理 2.1 在因子上分别取邻域，乘积在 $W_M\times W_N$ 上仍是双射，重排后把 $(x,y;v,w)$ 送到 $((x,y),(\exp_x(v),\exp_y(w)))$。截面和投影逐坐标保持，因而直接给出所需的微丛同构代表。

## 练习

<div data-mb-exercise="tmb02-euclidean-half-plane">

**2.1。** 在上半平面 $M=\{(x,y)\in\mathbb R^2:y>0\}$ 取欧氏度量。用直线测地线写出指数映射的全部定义域及定理 2.1 的比较映射的逆。说明为什么不存在对所有底点统一可用的正半径。

</div>

<div data-mb-exercise="tmb02-inversion-first-order">

**2.2。** 在正实轴上取换图 $h(a)=1/a$。计算 $h(a+v)-h(a)$ 与 $Dh(a)v$ 的差，并在 $|v|<a/2$ 时给出关于 $v$ 的二次余项上界。判断这两个换图公式在任意固定底点 $a>0$ 的零位移附近是否定义同一个芽。

</div>

<div data-mb-exercise="tmb02-torus-product">

**2.3。** 用圆的角位移给二维环面 $S^1\times S^1$ 找一个在全体底点上有效的切微丛平凡化代表。写出目标邻域、逆映射，并解释为何这个代表可以使用一个完整的 $\mathbb R^2$ 作为标准纤维。

</div>

<div data-mb-exercise="tmb02-arbitrary-neighborhood-union">

**2.4。** 在圆的切丛坐标中，把第二坐标分别限制在区间 $(-3\pi/2,\pi/2)$ 与 $(-\pi/2,3\pi/2)$。证明例 2.2 的公式在每一个条带上都单射，在并集上却失去单射性。解释这与定理 2.1 中比较半径的步骤有何关系。

</div>

<div data-mb-exercise="tmb02-chosen-comparison-and-diffeomorphisms">

**2.5。** 欧氏空间的比较为 $F(x,v)=(x,x+v)$。若 $f(x)=Ax+b$ 且 $A$ 可逆，证明 $(f\times f)\circ F=F\circ Tf$。再取 $f(x)=e^x$ 从 $\mathbb R$ 到 $(0,\infty)$，两边均取其欧氏度量，各写出这两种先后顺序给出的比较，并判断它们是否给出同一个芽。

</div>
