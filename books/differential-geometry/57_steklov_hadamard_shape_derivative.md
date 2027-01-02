# 第五十七章　单重 Steklov 特征值的 Hadamard 形状导数

本章将上一章的域变分方法用于 Steklov 特征值。与齐次 Dirichlet 扭转问题不同，Steklov 特征函数具有未知的边界值，并在边界上归一化。因此形状导数同时包含内部 Dirichlet 能量的变化与边界归一化的变化。首先证明单重特征值的可微性，再导出加权 Hadamard 公式。

## 57.1 单重特征值的可微分支

沿用第五十六章的加权环境、区域 $D_t$、向量场 $V$、法向速度 $\rho$ 及拉回后的型 $a_t,b_t$。取 $D$ 上一个单重正 Steklov 特征值 $\sigma$ 和归一化的实特征函数 $u$（指其内部调和延拓）。因此对任意 $v\in H^1(D)$，
$$
 a_0(u,v)=\sigma b_0(u,v),\qquad b_0(u,u)=1.
 \tag{57.1}
$$
单重性指此特征方程的内部解空间为一维。由第五十四章调和延拓的唯一性，这与边界特征空间为一维等价。

为了求导，先在固定空间 $H=H^1(D)$ 中选内积 $a=a_0+b_0$；由 (54.1)，它的范数与 $H^1$ 等价。令 $K$ 由 $a(Kh,v)=b_0(h,v)$ 定义。它对 $a$ 自伴、非负且紧：若 $h_j$ 在 $H$ 中有界，取迹后由 $H^{1/2}(\Sigma)\hookrightarrow L^2(\Sigma)$ 的紧性可取强收敛子列，而 Riesz 表示给 $\|K(h_j-h_k)\|_a\le \|\operatorname{Tr}(h_j-h_k)\|_\Sigma$。由 (57.1)，$K$ 的正特征值 $1/(1+\sigma)$ 单重。相应正交补 $H_\perp=\{h:a(h,u)=0\}$ 上，$I-(1+\sigma)K$ 有有界逆：紧自伴谱展开中，除去 $u$ 后，其他本征值与 $1/(1+\sigma)>0$ 有正的距离；在 $K$ 的核上该算子为单位算子。

为核对谱的对应关系，$Kh=\lambda h$ 且 $\lambda>0$ 蕴含 $a_0(h,v)=(\lambda^{-1}-1)b_0(h,v)$ 对全部 $v\in H$ 成立。取零迹测试函数得到调和性；反之亦成立，故 $K$ 的相应特征空间重数与 Steklov 特征空间重数相同。

令特征方程与归一化组成映射
$$
 \mathcal F(t,w,s)
  =\left[a_t(w,\cdot)-s b_t(w,\cdot),\ \tfrac12(b_t(w,w)-1)\right]
 \quad\text{到 }H^*\times\mathbb R .
$$
拉回型的光滑系数在紧闭包上给出 $C^1$ 映射。在 $(0,u,\sigma)$ 对未知量 $(w,s)$ 的导数把 $(h,k)$ 送为
$$
 \big[(a_0-\sigma b_0)(h,\cdot)-k b_0(u,\cdot),\ b_0(u,h)\big].
$$
对给定右端 $(F,\gamma)$，第一分量在 $u$ 处取值，得到 $k=-F(u)$。第二分量要求 $h=\gamma u+h_\perp$，因为 $b_0(u,h)=a(u,h)/(1+\sigma)$ 且 $b_0(u,u)=1$。于是 $h_\perp$ 的方程右端为 $F+k b_0(u,\cdot)$，在 $u$ 处取值为零；通过 $a$ 的 Riesz 表示，在 $H_\perp$ 上应用上述有界逆。由此解存在且唯一，并连续依赖于右端，故导数为 Banach 空间同构。

Banach 空间隐函数定理（见[来源说明](SOURCES.md#第五十六与五十七章)）遂给出经过 $(u,\sigma)$ 的 $C^1$ 分支 $(u_t,\sigma_t)$。它也是对应的有序特征值在小 $t$ 下的分支。为见这一点，拉回系数给出 $a_t$ 相对 $a_0$、$b_t$ 相对 $b_0$ 在二次型意义下介于 $1-C|t|$ 和 $1+C|t|$ 两倍之间；把 $a_t$ 在每个固定的迹上最小化，同一比较对边界调和能量也成立。由 (54.3)，每个固定编号的特征值连续；$\sigma$ 单重使邻近的有序特征值和它之间有间隙，小 $t$ 下只有对应编号留在这个间隙内。

具体地，固定迹并取极小能量后，变形的边界 Rayleigh 商与原 Rayleigh 商之比被夹在 $(1-C|t|)/(1+C|t|)$ 和 $(1+C|t|)/(1-C|t|)$ 之间（对零能量的常值迹直接取零）。因此由极小极大原理，每个固定编号连续；当原特征值单重时，可微分支即为相应有序编号。

## 57.2 加权 Steklov 谱的形状导数

写 $z=\operatorname{Tr}u$、$v_\nu=\partial_\nu u=\sigma z$。沿分支有 $a_t(u_t,u_t)=\sigma_t$、$b_t(u_t,u_t)=1$。由 (57.1)，求导第一式产生的 $2a_0(u,u'_0)$ 等于 $2\sigma b_0(u,u'_0)$；求导第二式则表明 $2b_0(u,u'_0)=-b'_0(u,u)$。故 $\sigma'_0=a'_0(u,u)-\sigma b'_0(u,u)$。

对调和的 $u$，令 $Q=|\nabla u|^2 V-2V(u)\nabla u$。用乘积法则展开 $\operatorname{div}_f Q$，两项 Hessian 互消，剩下的 $-2V(u)L_fu$ 为零；因此 $\operatorname{div}_f Q$ 正是 $a'_0(u,u)$ 在 (56.1) 中的被积式。其边界通量为
$$
 \langle Q,\nu\rangle=\rho(|\nabla_\Sigma z|^2-v_\nu^2)
                            -2v_\nu V_T(z).
$$
另一方面，$-\sigma b'_0(u,u)$ 中的切向项为 $-\sigma\int_\Sigma z^2\operatorname{div}_{\Sigma,f} V_T\,d\sigma_f$；在闭边界上分部积分，变为 $2\sigma\int_\Sigma z V_T(z)\,d\sigma_f$，恰和 $Q$ 的切向项抵消。得到
$$
 \boxed{\sigma'_0
  =\int_\Sigma
        \rho\left[|\nabla_\Sigma z|^2-\sigma^2 z^2
                               -\sigma H_f z^2\right]d\sigma_f .}
 \tag{57.2}
$$
三项分别来自切向 Dirichlet 能量、Steklov 边界条件确定的法向能量以及边界面积的归一化变分。由于 $|\nabla_\Sigma z|^2$ 与其余两项之间一般没有逐点大小关系，仅由 $\rho\ge0$ 不足以判定形状导数的统一符号，这与扭转刚度的情形不同。

公式中的 $H_f$ 为外法向约定下平均曲率的迹减去 $\partial_\nu f$，而非除以边界维数的平均值。这与 (56.1) 的面积密度变分一致。

## 57.3 积圆筒的轴向变分

取第五十五章的无权圆筒 $(0,a)\times S_r^1$，设 $a=4r$。由 (55.6) 在 $\beta=0$ 时的形式，$\sigma_1=2/a$ 为单重值：$1/r\cdot\tanh 2>1/(2r)=2/a$，其他非恒定圆周模式的特征值更高。其迹在两边界分支上为反号常值，两分支面积相同，故归一化后每一端满足 $\int z^2\,d\sigma=1/2$。仅将 $a$ 端以速度 $1$ 向外移动，另一端不动。两端均为全测地切片，$H=0$，且 $\nabla_\Sigma z=0$，故由 (57.2) 得 $\sigma'_0=-\sigma_1^2/2=-2/a^2$，与直接对 $2/(a+t)$ 求导相同。此例的权重为正的常数；若权重沿圆筒轴向变化，即使边界全测地，公式仍可能包含非零的 $H_f$ 项。

圆筒还说明特征值重数的重要性：改变长径比可以使两类最低模式的特征值重合，此时有序特征值可能在相交点切换分支，单一模式的导数一般不等于有序谱的导数。

## 习题

<div data-mb-exercise="ch57-ex01">

**练习 57.1。** 在无权 Euclidean 区域上，用平移不变性及 (57.2) 证明，对任一归一单重正特征值及其边界迹，
$$
 \int_\Sigma \nu\bigl[|\nabla_\Sigma z|^2-(\sigma^2+\sigma H)z^2\bigr]\,d\sigma=0.
$$
说明为何可以用在 $D$ 附近等于常向量的紧支撑变形场。

</div>

<div data-mb-exercise="ch57-ex02">

**练习 57.2。** 在同样无权的 Euclidean 情形下，将区域以 $x\mapsto(1+t)x$ 放大，推出 $\int_\Sigma (x\cdot\nu)[|\nabla_\Sigma z|^2-(\sigma^2+\sigma H)z^2]\,d\sigma=-\sigma$。在球上对一次球谐直接核对这个恒等式，并区分此直接计算和单重假设。

</div>

<div data-mb-exercise="ch57-ex03">

**练习 57.3。** 取加权积圆筒 $(0,a)\times Y$ 与环境权重 $f(s,y)=bs$，设两端常值子空间的正特征值恰为全谱中的单重值。只沿外法向移动 $a$ 端，以 (57.2) 及练习 54.3 的显式公式两种方式求长度导数，核对 $H_f$ 的符号；同时给出 $b=0$ 的结果。

</div>

<div data-mb-exercise="ch57-ex04">

**练习 57.4。** 固定一阶加权体积，证明单重正 Steklov 特征值对所有此类变形均为驻值，当且仅当 $|\nabla_\Sigma z|^2-(\sigma^2+\sigma H_f)z^2$ 在整个边界恒定。若边界不连通，是否仅要求各分支分别恒定？

</div>

<div data-mb-exercise="ch57-ex05">

**练习 57.5。** 区域固定，只将其环境权重改为 $f+t h$，$h$ 是光滑实函数。对一支单重正特征值求导，并核对 $h$ 为常数时的结果。若 $h\ge0$ 且支撑在内部，判断导数的符号及何时严格。

</div>

[查看本章题解](SOLUTIONS.md#第五十七章)
