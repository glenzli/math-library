# 第十一章　Lie 群的余切丛怎样积分线性 Poisson 括号

给一个群元素 $g$ 加上一个协向量，本来只是在群上记录一个线性读数。这个读数如果沿左平移送回单位元，会得到一个 $\mathfrak g^*$ 中的点；沿右平移送回去，却可能得到另一个点。这两个点恰能成为一条箭头的起点和终点。下面算出箭头何时可以复合、典范辛形式为何随乘法相加，以及底空间上出现的是第三章的括号还是它的负号。

## 11.1 左读数为源，右读数为靶

设 $G$ 为有限维 Lie 群，单位元记 $e$，Lie 代数 $\mathfrak g=T_eG$ 的括号按左不变向量场定义。对 $g\in G$、$\mu\in\mathfrak g^*$，沿用第三章的左余伴随作用：
$$
(g\cdot\mu)(a)=\mu(\operatorname{Ad}_{g^{-1}}a),
\qquad a\in\mathfrak g .
$$
给定 $\eta_g\in T_g^*G$，令
$$
\mu=(D_eL_g)^*\eta_g,\qquad \nu=(D_eR_g)^*\eta_g ,
\tag{11.1}
$$
其中 $L_g$、$R_g$ 分别是群中的左、右平移。由 $D_eL_g(a)=D_eR_g(\operatorname{Ad}_g a)$，有 $\mu=\nu\circ\operatorname{Ad}_g$，故 $\nu=g\cdot\mu$。把 $T^*G$ 用左读数平凡化成 $G\times\mathfrak g^*$，则以 $(g,\mu)$ 表示一条从 $\mu$ 到 $g\cdot\mu$ 的箭头。

**命题 11.1（余伴随作用群胚）。** 下式在 $G\times\mathfrak g^*$ 上给出 Lie 群胚：
$$
\begin{aligned}
 s(g,\mu)&=\mu,\qquad t(g,\mu)=g\cdot\mu,\\
 (g,h\cdot\mu)(h,\mu)&=(gh,\mu),\\
 1_\mu&=(e,\mu),\qquad (g,\mu)^{-1}=(g^{-1},g\cdot\mu).
\end{aligned}
\tag{11.2}
$$

**证明。** $s$ 是投影，$t$ 在固定 $g$ 时是对偶空间上的线性可逆映射，所以两者是浸没，也都因单位存在而满。可复合条件恰要求第一个箭头的起点为 $h\cdot\mu$。结合律来自群乘法与 $(gh)\cdot\mu=g\cdot(h\cdot\mu)$；单位、逆元公式可直接代回两次复合核对。各映射由群结构和线性作用得出，均光滑。

## 11.2 典范一形式本身就随乘法相加

设 $\theta^L_g:T_gG\to\mathfrak g$ 为左 Maurer–Cartan 形式，即 $\theta^L_g(V)=D_gL_{g^{-1}}(V)$。$T^*G$ 的典范一形式 $\theta$ 在左平凡化中是
$$
\theta_{(g,\mu)}(V,\dot\mu)=\langle\mu,\theta^L_g(V)\rangle .
\tag{11.3}
$$
因为典范形式只读取投影到 $G$ 的速度，这里不会出现 $\dot\mu$ 的系数。

**定理 11.2（余切群胚是辛群胚）。** 以式 (11.2) 为群胚结构，$T^*G$ 的典范辛形式 $\Omega=-d\theta$ 满足第十章的乘法条件；更强地，
$$
m^*\theta=\operatorname{pr}_1^*\theta+\operatorname{pr}_2^*\theta.
\tag{11.4}
$$

**证明。** 记 $m_G$ 为群乘法。左右平移的链式法则给出
$$
\theta^L_{gh}(D m_G(V,W))
 =\operatorname{Ad}_{h^{-1}}\theta^L_g(V)+\theta^L_h(W)
\tag{11.5}
$$
对 $V\in T_gG,W\in T_hG$。例如可把这两个速度写为 $g\exp(ta),h\exp(tb)$ 的起始速度；乘积 $g\exp(ta)h\exp(tb)=gh\exp(t\operatorname{Ad}_{h^{-1}}a)\exp(tb)$ 在 $t=0$ 求导便是上式。对可复合对 $((g,h\cdot\mu),(h,\mu))$，右侧第一项与 $\mu$ 配对化为 $\langle h\cdot\mu,\theta^L_g(V)\rangle$，第二项是 $\langle\mu,\theta^L_h(W)\rangle$。按照式 (11.3)，这正好是两个输入箭头的典范一形式读数之和。故式 (11.4) 成立；取负外微分得乘法辛形式条件。典范形式的非退化性可由余切坐标 $\Omega=\sum_i dq^i\wedge dp_i$ 直接检查。

## 11.3 两个不变向量场的符号差

对 $G$ 上向量场 $V$，记纤维线性函数 $P_V(\eta_g)=\eta_g(V(g))$。在余切坐标 $(q,p)$ 中 $P_V=\sum_i p_i V^i(q)$，由本书 $\iota_{X_F}\Omega=-dF$ 的约定，
$$
\{P_V,P_W\}_{T^*G}=-P_{[V,W]}.
\tag{11.6}
$$
确实，代入坐标括号 $\sum_i(F_{q^i}H_{p_i}-F_{p_i}H_{q^i})$，所得一次项系数为 $W^i\partial_i V^j-V^i\partial_i W^j$，恰是 $-[V,W]^j$。

**定理 11.3（底空间为第三章的 Lie–Poisson 结构）。** 由定理 10.2 在 $\mathfrak g^*$ 上诱导出的括号满足 $\{\ell_a,\ell_b\}=\ell_{[a,b]}$，其中 $\ell_a(\mu)=\mu(a)$。因此 $T^*G$ 给出这个线性 Poisson 流形的一个全局辛群胚积分。

**证明。** 按照式 (11.1)，$t^*\ell_a=P_{a^R}$，其中 $a^R(g)=D_eR_g a$ 是右不变向量场。反演把 $a^L$ 送到 $-a^R$，从而由微分同胚保持向量场括号知 $[a^R,b^R]=-[a,b]^R$。这个负号和式 (11.6) 的负号抵消，得到
$$
\{t^*\ell_a,t^*\ell_b\}_{T^*G}=P_{[a,b]^R}=t^*\ell_{[a,b]}.
$$
由于 $t$ 满，底括号在线性函数上为所求；第三章定理 3.1 说明这些值确定整个光滑括号。如果使用左不变场以 $s$ 读出线性函数，则式 (11.6) 的负号不抵消：这也核对了 $s$ 是反 Poisson。余切群胚的存在性在这里由具体构造得出，不是对任意 Poisson 流形的积分定理。

**推论 11.4（轨道、稳定群与单位处锚）。** 从 $\mu$ 可到达的对象恰是余伴随轨道 $G\cdot\mu$，$\mu$ 的稳定群由 $\{g:g\cdot\mu=\mu\}$ 给出。源纤维 $s^{-1}(\mu)$ 与 $G$ 微分同胚。第十章的单位处同构 $I$ 在左平凡化下把 $a\in\ker Ds|_{(e,\mu)}\cong\mathfrak g$ 送到余切向量 $-a$。

**证明。** 前三句直接读式 (11.2)：固定 $\mu$ 后，任意 $g$ 都给出一条箭头，乘法与逆元都来自群。在单位处切向量写成 $(a,\alpha)$，其中 $\alpha\in\mathfrak g^*$，$Ds$ 取第二项，单位微分 $Du$ 为 $\beta\mapsto(0,\beta)$。从式 (11.3) 取负外微分，在一横一竖的槽上给 $\Omega((a,0),(0,\beta))=\langle\beta,a\rangle$，故式 (10.4) 恰给 $I(a)=-a$。例如锚 $Dt(a,0)$ 作用在线性函数 $\ell_b$ 上是 $\frac{d}{dt}|_0\,\mu(\operatorname{Ad}_{\exp(-ta)}b)=-\mu([a,b])$，恰等于 $\pi^\sharp(-a)$ 的读数。此处的负号与靶括号为正的约定同时相容。

**例题 11.5（实直线仿射群）。** 求余切群胚的靶并直接核对其线性括号。

**解。** 令群元素 $(a,b)$ 表示 $x\mapsto ax+b$，$a>0$，群乘法为 $(a,b)(c,d)=(ac,b+ad)$。基 $H,X$ 分别对应伸缩和平移，$[H,X]=X$。写源坐标 $(u,v)=(\mu(H),\mu(X))$。用矩阵 $\begin{pmatrix}a&b\\0&1\end{pmatrix}$ 共轭得到 $\operatorname{Ad}_{(a,b)}H=H-bX$、$\operatorname{Ad}_{(a,b)}X=aX$，故
$$
t(a,b,u,v)=(u+bv/a,\ v/a).
$$
又 $\theta=u\,da/a+v\,db/a$，所以标准余切坐标为 $p_a=u/a,\ p_b=v/a$。靶的两个坐标写成 $a p_a+b p_b,\ p_b$，其括号是 $p_b$，正是靶的第二坐标，核对 $\{\ell_H,\ell_X\}=\ell_X$。这里源固定时可达对象为同一符号的 $v$ 半平面（若 $v\ne0$），或仅原来的点（若 $v=0$）：当 $v\ne0$，可先用 $a>0$ 调任意同号的 $v/a$，再用 $b$ 调第一坐标。

可对照 Eckhard Meinrenken 的 [Introduction to Poisson Geometry](https://www.math.utoronto.ca/mein/teaching/MAT1341_PoissonGeometry/Poisson8.pdf) 中余切群胚积分的例子；使用其他文献时，应先核对左、右平凡化以及 $\iota_{X_f}\omega$ 的正负号。

## 习题

[查看本章题解](SOLUTIONS.md#第十一章)

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 取 $G=\mathbb R^n$ 的加法群。写出其余切群胚的乘法与辛形式，并找一个明确的辛群胚同构，将它同例题 10.5 中底空间 $(\mathbb R^n)^*$ 上的零 Poisson 模型对上。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 直接从式 (11.3) 算反演 $(g,\mu)\mapsto(g^{-1},g\cdot\mu)$ 对典范一形式的拉回，核对第十章的反辛公式。

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在例题 11.5 的仿射群余切群胚中用标准余切坐标核对两个源函数的括号、两个靶函数的括号，以及全部交叉括号。再求当 $v=0$ 或 $v\ne0$ 时对象 $(u,v)$ 的稳定群。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 取 $G=SO(3)$，用标准欧氏内积把 $\mathfrak{so}(3)^*$ 识别为 $\mathbb R^3$。判断从 $\mu$ 到 $\nu$ 何时存在箭头，求零点及非零点的稳定群，并说明源纤维是否因 $\mu$ 而改变。

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 将 $T_{(g,\mu)}(G\times\mathfrak g^*)$ 用左平凡化写成 $\mathfrak g\times\mathfrak g^*$。由式 (11.3) 直接算 $\Omega((a,\alpha),(b,\beta))$，由此解出源线性函数 $s^*\ell_c$ 的 Hamilton 场，并核对源括号的符号。

</div>
