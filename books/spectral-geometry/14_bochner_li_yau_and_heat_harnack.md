# 第十四章　Bochner 公式、Li–Yau 估计与谱隙

热核的积分是 $1$，却不告诉我们热量在两个位置之间移得有多快。一个有用的量不是温度本身的梯度，而是对数温度的空间梯度与时间导数之差。热方程让这个差等于对数温度的负 Laplace；Bochner 公式接着给出，其中二次增长的部分可以由非负 Ricci 曲率保住。最后沿一条匀速最短路积分，便把局部微分不等式变成两个时空点之间的比较。

## 14.1 Bochner 公式与 Ricci 曲率项

本章先设 $(M,g)$ 为 $d\ge1$ 维闭连通黎曼流形，写 $\Delta=\operatorname{div}\nabla$。曲率约定与《微分流形与黎曼几何》第十章相同：$R(X,Y)=\nabla_X\nabla_Y-\nabla_Y\nabla_X-\nabla_{[X,Y]}$，单位球的 Ricci 为正。

**引理 14.1（对函数的 Bochner 公式）。** 对光滑实函数 $f$，
$$
\frac12\Delta|\nabla f|^2
=|\nabla^2 f|^2+\langle\nabla f,\nabla\Delta f\rangle
 +\operatorname{Ric}(\nabla f,\nabla f).
\tag{14.1}
$$

**证明。** 在一点选正规正交标架，记 $\nabla_i$ 为沿第 $i$ 个标架向量取协变导数；下述二次协变导数按张量理解。在该点对 $|\mathrm df|^2$ 两次微分再取迹，先得到 $|\nabla^2 f|^2$ 和一项 $\langle\mathrm df,\operatorname{tr}\nabla^2(\mathrm df)\rangle$。对后一协向量的第 $j$ 个分量，Hessian 的对称性把 $\sum_i\nabla_i\nabla_i(\mathrm df)_j$ 写成 $\sum_i\nabla_i\nabla_j(\mathrm df)_i$。交换两个协变导数，留下 $\nabla_j\Delta f$ 和
$$
-\sum_i \mathrm df\bigl(R(e_i,e_j)e_i\bigr)
=\sum_i\langle R(e_i,e_j)\nabla f,e_i\rangle
=\operatorname{Ric}(e_j,\nabla f).
$$
第一个负号来自曲率在协向量上相对于在向量上的作用符号；第二个等号使用曲率在最后两变量反对称。再与 $\mathrm df$ 配对即得 (14.1)。

## 14.2 Li–Yau 梯度估计

**定理 14.2（闭流形上非负 Ricci 的 Li–Yau 不等式）。** 若 $\operatorname{Ric}\ge0$，$u$ 是 $M\times(0,T]$ 上平滑正热方程解，则
$$
|\nabla\log u|^2-\partial_t\log u\ \le\ \frac{d}{2t}.
\tag{14.2}
$$
不需要假设 $u$ 在 $t=0$ 有光滑或有限的初值。

**证明。** 令 $f=\log u$。由 $u_t=\Delta u$ 和链式法则，
$$
f_t=\Delta f+|\nabla f|^2,\qquad P=|\nabla f|^2-f_t=-\Delta f .
$$
由于度量不随时间变，$\Delta$ 可和 $\partial_t$ 交换，故 $(\Delta-\partial_t)P=\Delta|\nabla f|^2$。由 (14.1) 并用 $\nabla\Delta f=-\nabla P$，得
$$
\bigl(\Delta-\partial_t+2\langle\nabla f,\nabla(\,\cdot\,)\rangle\bigr)P
=2|\nabla^2 f|^2+2\operatorname{Ric}(\nabla f,\nabla f)
\ge\frac{2}{d}P^2 .
\tag{14.3}
$$
末步用 Hessian 特征值的平方和至少是迹平方除以 $d$。现在任取 $\delta>0$，在 $\delta\le t\le T_0\le T$ 上设 $G=(t-\delta)P$。记式 (14.3) 左边的线性算子为 $\mathcal L$；对 $t>\delta$，
$$
\mathcal L G\ \ge\ \frac{1}{t-\delta}\left(\frac{2}{d}G^2-G\right).
$$
$G$ 在 $\delta$ 时为零。若时空最大值为正，它在 $t>\delta$ 取得；在最大处漂移项为零、空间 Laplace 非正、时间导数非负，因此 $\mathcal LG\le0$，即 $G\le d/2$。若最大值非正，结论也立即成立。对任意固定 $t>0$，令 $\delta\downarrow0$，得到 (14.2)。位于所取时间带末端的最大点用左时间导数，论证不变。

**例题 14.3（欧氏高斯的常数）。** 欧氏 $\mathbb R^d$ 的高斯解
$$
u(t,x)=(4\pi t)^{-d/2}\exp(-|x|^2/(4t))
$$
满足 $\nabla\log u=-x/(2t)$、$\partial_t\log u=-d/(2t)+|x|^2/(4t^2)$，所以 (14.2) 在这个平直模型中正好取等。它不是对闭流形上取等条件的分类，却能核对时间尺度和常数符号。

## 14.3 抛物 Harnack 不等式

**推论 14.4（抛物 Harnack 比较）。** 在定理 14.2 的假设下，若 $0<s<t\le T$，$x,y\in M$，则
$$
u(s,x)\le u(t,y)
\left(\frac{t}{s}\right)^{d/2}
\exp\left(\frac{d_g(x,y)^2}{4(t-s)}\right).
\tag{14.4}
$$
对非负光滑热解也成立。

**证明。** 沿时间区间 $[s,t]$，取从 $x$ 到 $y$ 的常速最短路 $\gamma$，闭流形的完备性保证存在。对数温度沿该路的导数满足
$$
\frac{\mathrm d}{\mathrm d\tau}f(\tau,\gamma(\tau))
=f_\tau+\langle\nabla f,\dot\gamma\rangle
\ge -\frac d{2\tau}-\frac14|\dot\gamma|^2.
$$
其中用 (14.2) 以 $|\nabla f|^2-d/(2\tau)$ 代换 $f_\tau$ 的下界，再将梯度与速度的内积完成平方。积分得对数差下界，常速性给 $\int_s^t|\dot\gamma|^2=d_g(x,y)^2/(t-s)$；取指数即为 (14.4)。若 $u$ 仅非负，对每个 $\varepsilon>0$，$u+\varepsilon$ 是正热解；将式对它使用再令 $\varepsilon\downarrow0$，直接给非负情形，无需在零温度处取对数。

**命题 14.5（热核严格正与一个局部体积读数）。** 若 $M$ 闭连通且 $\operatorname{Ric}\ge0$，对每个 $t>0$ 和 $x,y\in M$ 有 $k(t,x,y)>0$，并且
$$
\frac1{\operatorname{vol}(M)}
 \le k(t,x,x)
 \le\frac{2^{d/2}e^{1/4}}{\operatorname{vol}B(x,\sqrt t)}.
\tag{14.5}
$$
对任意 $x,y$，还有
$$
k(t,x,y)\ge
\frac{2^{-d/2}}{\operatorname{vol}(M)}\exp\!\left(-\frac{d_g(x,y)^2}{2t}\right).
\tag{14.6}
$$

**证明。** 固定源点 $x$，由第十三章，$u(\tau,z)=k(\tau,x,z)$ 是非负光滑热解且积分为 $1$。在时刻 $t/2$ 至少某处温度正，(14.4) 把正性传给时刻 $t$ 的每个 $y$。对角下界用半群和 Cauchy–Schwarz：
$$
k(t,x,x)=\int_M k(t/2,x,z)^2\,\mathrm dV_g(z)
\ge\frac{(\int_M k(t/2,x,z)\,\mathrm dV_g(z))^2}{\operatorname{vol}(M)}
=\frac1{\operatorname{vol}(M)} .
$$
上界用 (14.4) 比较 $(t,x)$ 和 $(2t,z)$。当 $d_g(x,z)\le\sqrt t$，有 $k(t,x,x)\le2^{d/2}e^{1/4}k(2t,x,z)$；沿球积分，再用总质量 $1$ 即得。最后，比较 $(t/2,x)$ 与 $(t,y)$，并用已证的对角下界，得 (14.6)。

式 (14.6) 的前因子使用全局体积，不声称是短时间的精确点态渐近。局部体积、距离和曲率可以给更精细的高斯型界。原始梯度估计和 Harnack 论证见 [Li 与 Yau，*On the parabolic kernel of the Schrödinger operator*](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6384-11511_2006_Article_BF02399203.pdf) §1–2；本章只证明固定度量、闭流形、非负 Ricci 的基本情形。

## 14.4 Lichnerowicz–Obata 谱隙与等号刚性

在圆球上沿一根固定的轴读高度，经过最高点的一条大圆读到的是余弦。这个函数在极点附近向各个方向弯曲得一样，Hessian 只有迹的部分。对一般流形，把本征函数的 Hessian 分成迹和无迹两部分，就能估计最低频率。若估计达到等号，所有方向的二阶导数再次由同一个函数值决定。沿从最高点出发的测地线积分这个条件，就能重建每一层等高面的度量。

**定理 14.6（Lichnerowicz–Obata）。** 设 $(M,g)$ 为 $d\ge2$ 维闭连通黎曼流形，且 $\operatorname{Ric}\ge(d-1)\kappa g$，其中 $\kappa>0$。则 $-\Delta$ 的第一正特征值满足 $\lambda_1\ge d\kappa$。等号成立当且仅当 $(M,g)$ 等距于半径 $1/\sqrt\kappa$ 的圆球面。

**证明。** 第十一章给出离散谱，结合第十三章可将每个 $L^2$ 本征函数用 $f=e^{t\lambda}H_tf$ 写成光滑函数。对实本征函数 $f$、$-\Delta f=\lambda f$ 且 $\lambda>0$，在闭流形上积分 (14.1) 并分部积分，得到

$$
\begin{aligned}
\lambda\int_M |\nabla f|^2\,\mathrm dV_g
&=\int_M \bigl(|\nabla^2 f|^2+\operatorname{Ric}(\nabla f,\nabla f)\bigr)\,\mathrm dV_g\\
&\ge\frac1d\int_M(\Delta f)^2\,\mathrm dV_g+(d-1)\kappa\int_M|\nabla f|^2\,\mathrm dV_g.
\end{aligned}
\tag{14.7}
$$

右侧第一项来自 $|\nabla^2 f|^2=|\nabla^2 f-(\Delta f/d)g|^2+(\Delta f)^2/d$。由 $\int|\nabla f|^2=\lambda\int f^2$，(14.7) 给 $(1-1/d)\lambda\ge(d-1)\kappa$。若 $\lambda=d\kappa$，两个连续的非负误差项的积分都为零，特别有

$$
\nabla^2 f=-\kappa f\,g .
\tag{14.8}
$$

**等号情形。** 由于 $\lambda>0$，积分本征方程得 $\int_M f\,\mathrm dV_g=0$。因此可取最大点 $p$，使 $A=f(p)>0$、$\nabla f(p)=0$。沿任一从 $p$ 出发的单位速测地线 $\gamma$，式 (14.8) 给 $(f\circ\gamma)''=-\kappa(f\circ\gamma)$，所以

$$
f(\gamma(r))=A\cos(\sqrt\kappa\,r).
\tag{14.9}
$$

记 $R=\pi/\sqrt\kappa$，$r(x)=d_g(p,x)$。由 Bonnet–Myers 界 $r(x)\le R$（《微分流形与黎曼几何》第十七章）。对到 $x$ 的最短段使用 (14.9)，得 $f(x)=A\cos(\sqrt\kappa\,r(x))$。反过来，对任一起始方向，将 (14.9) 与终点距离的这个公式比较。余弦在 $[0,\pi]$ 上单调，故从 $p$ 出发的每一条单位速测地线在参数 $0\le r\le R$ 时都达到对应距离。

当 $0<r(x)<R$，由 $r(x)=\kappa^{-1/2}\arccos(f(x)/A)$ 可知距离光滑。它是 $1$-Lipschitz，且沿任一到 $x$ 的最短段，终点处沿速度的导数为 $1$，故 $\nabla r$ 就是该终端单位速度。任意两条这样的段在终点具有相同位置和速度，因而重合。于是用 $r$ 和初始单位方向 $\theta\in S(T_pM)$ 可以参数化 $0<r<R$ 的区域。参数化的逆也光滑。沿 $-\nabla r$ 流回一个足够小的正半径，在正常坐标中即可读出初始方向，且该流随初值和时间光滑变化。

由 (14.8) 和 $f=A\cos(\sqrt\kappa\,r)$ 的链式法则，在这个区域有

$$
\nabla^2 r=\sqrt\kappa\cot(\sqrt\kappa\,r)(g-\mathrm dr\otimes\mathrm dr).
\tag{14.10}
$$

极坐标下径向量为 $\nabla r$，故 $g=\mathrm dr^2+h_r$，其中 $h_r$ 是初始方向球上的一族度量。对切向量求导，$\partial_r h_r=2\nabla^2 r|_{\mathrm{tan}}$，因为 $\mathcal L_{\nabla r}g=2\nabla^2 r$。解 (14.10) 给出的标量方程，得到 $h_r/\sin^2(\sqrt\kappa\,r)$ 与 $r$ 无关。在 $r\downarrow0$ 的正常坐标下，$r^{-2}h_r$ 趋于由 $g_p$ 诱导的单位方向球度量，所以

$$
g=\mathrm dr^2+\frac{\sin^2(\sqrt\kappa\,r)}{\kappa}\,g_{S(T_pM)}.
\tag{14.11}
$$

当 $r\uparrow R$，切向球的直径由 (14.11) 趋于零。单位方向球连通，因而任意两条从 $p$ 出发的单位速测地线在 $R$ 时到达同一点 $q$。每个距离为 $R$ 的点可由一条最短段到达，所以它就是 $q$。式 (14.11) 给出圆球去掉两极以后到 $M\setminus\{p,q\}$ 的光滑等距。在维数至少二，删去有限个点不改变剩余点之间的距离。若最短测地线经过被删点，可在任意小坐标球中用绕开该点且长为 $O(\epsilon)$ 的弧替代半径 $\epsilon$ 内的一小段。该等距因而延拓到两个完备空间的距离等距。

为检查延拓在极点处的光滑性，先在目标极点附近选一组基准点，使到它们的平方距离函数组成局部坐标。具体地，从目标极点沿一组正交单位向量各走距离 $\epsilon$，平方距离函数在极点的梯度就是相应的单位向量乘 $-2\epsilon$。基准点在等距下有距源极点同样近的原像。取 $\epsilon$ 足够小，保证源端对应的平方距离函数也在凸正常邻域内光滑，则目标坐标的拉回正是这些光滑函数。交换源与目标可证逆也光滑。连续性再将度量等式延到两极。

反过来，半径 $1/\sqrt\kappa$ 的圆球的任一非零线性坐标限制满足 (14.8)，取迹给特征值 $d\kappa$。谱估计说明这是第一正特征值。等号刚性的原始论证见 [Obata，*Certain conditions for a Riemannian manifold to be isometric with a sphere*](https://doi.org/10.2969/jmsj/01430333)。

## 习题

[查看本章题解](SOLUTIONS.md#第十四章)

<div data-mb-exercise="ch14-ex01">

**练习 14.1。** 对例题的欧氏高斯，直接比较两个时空点，证明 (14.4) 在该模型成立，并给出使它取等的 $x,y,s,t$ 的关系。不要用闭流形的最大值论证代替纯代数核对。

</div>

<div data-mb-exercise="ch14-ex02">

**练习 14.2。** 在半径为 $1$ 的圆 $S^1=\mathbb R/(2\pi\mathbb Z)$ 上，取 $u(t,\theta)=1+a e^{-t}\cos\theta$，$0<a<1$。求 $|\nabla\log u|^2-\partial_t\log u$ 在 $\theta=0$ 和 $\theta=\pi$ 的值，并直接核对这两点满足 (14.2)。

</div>

<div data-mb-exercise="ch14-ex03">

**练习 14.3。** 对任意 $R>0$，用 (14.4) 将 $(t,x)$ 的对角热核同整个 $B(x,R)$ 上在时刻 $t+R^2$ 的核比较。积分后在 (14.5) 的上界中改用这个任意球半径，写出因子如何依赖 $t,R$。

</div>

<div data-mb-exercise="ch14-ex04">

**练习 14.4。** 将度量置换为 $\widetilde g=c^2g$，$c>0$。求相应热核 $\widetilde k(t,x,y)$，核对 (14.2) 的左端和 (14.4) 的指数在这个空间与时间缩放下如何变化。

</div>

<div data-mb-exercise="ch14-ex05">

**练习 14.5。** 在闭连通非负 Ricci 流形上，设 $f\ge0$ 连续且不恒为零。求证 $H_tf$ 对每个 $t>0$ 处处严格为正；说明若去掉连通性，哪一条结论失败，以及能保留怎样的分支版本。

</div>

<div data-mb-exercise="ch14-ex06">

**练习 14.6。** 在半径 $r_0$ 的圆球 $S^d_{r_0}\subset\mathbb R^{d+1}$ 上，设 $d\ge2$。计算 $f_b(x)=\langle b,x\rangle$ 的 Hessian，证明第一正本征空间恰由这些函数组成。证明维数上界时，可考虑 (14.8) 如何沿测地线确定函数。

</div>

<div data-mb-exercise="ch14-ex07">

**练习 14.7。** 将半径 $r_0$ 的圆球按对跖映射作商，得到 $\mathbb{RP}^d$ 的度量，其中 $d\ge2$。用第十章的球谐分解计算商的第一正特征值，并与定理 14.6 的 Ricci 下界比较。

</div>

<div data-mb-exercise="ch14-ex08">

**练习 14.8。** 在定理 14.6 的假设下，取光滑函数 $f$，令 $\bar f=\operatorname{vol}(M)^{-1}\int_M f\,\mathrm dV_g$。用 $f-\bar f$ 的谱展开给出 Poincaré 不等式常数 $1/(d\kappa)$ 和 $\|H_tf-\bar f\|_2$ 在 $t>0$ 的指数衰减率。判定非恒定 $f$ 何时能在这两个估计中取等。

</div>

<div data-mb-exercise="ch14-ex09">

**练习 14.9。** 给乘积 $S^a_{r_1}\times S^b_{r_2}$ 取乘积度量，其中 $a,b\ge2$。计算定理 14.6 可用的最大 $\kappa$ 和第一正特征值，不用等号刚性直接证明这个谱估计严格。

</div>
