# 第二十八章　测地线的路线相同，走法却不同

不同的黎曼度量可具有相同的无参数测地线，却不必具有相同的弧长参数或仿射联络。本章首先研究一般无挠联络的射影等价及参数变换，再说明该条件对 Levi-Civita 联络的进一步限制。

## 28.1 切向的加速度只需要换参数

设 $\nabla$ 和 $\widehat\nabla$ 是流形 $M$ 上的光滑无挠联络，维数 $n\ge2$。以下考虑速度处处非零的正则曲线。称带参数 $t$ 的曲线为 $\nabla$ 的**仿射测地线**，若 $\nabla_{\dot\gamma}\dot\gamma=0$；若存在保向的局部参数变换使其成为仿射测地线，则称其轨迹为 $\nabla$ 的**无参数测地线**。两联络若具有相同的局部无参数测地线，称为射影等价。该等价关系不要求全程仿射参数的定义区间相同。

**引理 28.1（沿切向加速的换钟）。** 正则曲线 $\gamma(t)$ 是无参数测地线，当且仅当 $\nabla_{\dot\gamma}\dot\gamma$ 处处平行于 $\dot\gamma$。若 $\nabla_{\dot\gamma}\dot\gamma=\lambda(t)\dot\gamma$，取保向参数 $s(t)$ 时，仿射条件是 $s''=\lambda s'$。

**证明。** 改用参数 $s$ 后，写 $v=d\gamma/dt$、$w=d\gamma/ds$，则 $v=s'w$，沿曲线的乘积法则给
$$
 \nabla_vv=s''w+(s')^2\nabla_ww .
$$
若右侧第二项为零，原加速度即与速度平行。反之，由正则性知切向系数 $\lambda$ 光滑；取正初值，解得 $s'(t)=s'(0)\exp(\int_0^t\lambda(\tau)\,d\tau)$，代入并消去切向项即得 $\nabla_ww=0$。参数基点可任意选取，此处记为 $t=0$。

## 28.2 一个代数判据辨认全部射影差

两套联络的差定义为 $A(X,Y)=\widehat\nabla_XY-\nabla_XY$。联络乘积法则的非张量项相消，因而 $A$ 是逐点双线性的；无挠性使它在 $X,Y$ 间对称。

**定理 28.2（纯迹差恰是不改变路线的差）。** 两套无挠联络射影等价，当且仅当存在光滑一形式 $\psi$ 满足
$$
 A(X,Y)=\psi(X)Y+\psi(Y)X.
 \tag{28.1}
$$
它是唯一的，且 $\psi(X)=\operatorname{tr}(Y\mapsto A(X,Y))/(n+1)$。

**证明。** 若两联络射影等价，则过任一点、以任一非零速度 $v$ 出发的 $\nabla$ 仿射测地线可重新参数化为 $\widehat\nabla$ 仿射测地线。由引理 28.1，其 $\widehat\nabla$ 加速度在初始点平行于 $v$，即 $A(v,v)\in\operatorname{span}(v)$。反之，若该条件对所有点和速度成立，则任一 $\nabla$ 仿射测地线关于另一联络的加速度恒为切向，故可经参数变换成为其仿射测地线；交换两联络同理。

为刻画点上的对称双线性映射 $A$，取一组基 $e_i$ 并写 $A(e_i,e_i)=2\psi_i e_i$。将条件应用于 $e_i+e_j$，知 $A(e_i,e_j)$ 无 $e_i,e_j$ 以外分量，写成 $a e_i+b e_j$。平行于 $e_i+e_j$ 给 $\psi_i+a=\psi_j+b$，平行于 $e_i-e_j$ 给 $\psi_i-a=-(\psi_j-b)$。解得 $a=\psi_j,b=\psi_i$。因此 (28.1) 对一组基成立，故对任意输入成立，这里将 $\psi$ 定义为该基上取值 $\psi(e_i)=\psi_i$ 的线性形式；该构造对任意输入给出 (28.1)，且蕴含 $A(v,v)=2\psi(v)v$。对 (28.1) 左右把 $Y$ 当变量取迹，第一项给 $n\psi(X)$，第二项给 $\psi(X)$。这给坐标无关的唯一公式，并证明得到的 $\psi$ 在各点光滑。

沿 $\nabla$ 的仿射测地线 $\gamma(t)$，要改用 $\widehat\nabla$ 的仿射参数，便解 $(\log s')'=2\psi(\dot\gamma)$。积分得到 $s'(t)=s'(t_0)\exp(2\int_{\gamma|_{[t_0,t]}}\psi)$。若 $\psi=dF$，则积分恰为 $F(\gamma(t))-F(\gamma(t_0))$，只依赖端点；反之，若一个连通分支上任意分段光滑路径的积分均只依赖端点，则从固定基点定义路径积分所得函数局部光滑，沿短坐标线求导即得 $\psi=dF$。若只比较某一条测地线上的参数，不必要求全局恰当性。下面的 Levi-Civita 情形确属全局恰当。

## 28.3 两套度量的体积比给出这把钟

令 $g,\widehat g$ 为正定 Riemann 度量，联络各自取 Levi-Civita。记 $J=dV_{\widehat g}/dV_g$ 为两套正体积密度的比值；这个函数在不可定向流形上也有定义。

**推论 28.3（体积比的射影换参数公式）。** 若两度量具有相同的无参数测地线，则其差一形式为
$$
 \psi=\frac{1}{n+1}d\log J .
 \tag{28.2}
$$
特别地，$J$ 为常数时两联络相同；沿 $g$ 的仿射测地线，$\widehat g$ 的仿射参数满足 $s'(t)=C\,J(\gamma(t))^{2/(n+1)}$，其中 $C>0$ 可按初始速度归一化。

**证明。** 用 $g^{jk}$ 收缩度量相容式 $\partial_i g_{jk}=\Gamma^p_{ij}g_{pk}+\Gamma^p_{ik}g_{jp}$，左侧为 $\partial_i\log\det(g_{jk})$，右侧为 $2\sum_j\Gamma^j_{ij}$。因此
$$
 \sum_j\Gamma^j_{ij}=\partial_i\log\sqrt{\det(g_{jk})}.
$$
对 $\widehat g$ 作同样计算并相减，得 $\operatorname{tr}(Y\mapsto A(\partial_i,Y))=\partial_i\log J$，其中 $J=\sqrt{\det(\widehat g_{jk})/\det(g_{jk})}$。由定理 28.2 的迹公式即得 (28.2)。若 $J$ 恒定，$\psi=0$ 使 (28.1) 的差为零。把 (28.2) 代入上一节的参数方程并积分即可得到关于 $s'$ 的式子。

**推论 28.4（正定保角且同路线只能是常倍数）。** 若 $\widehat g=e^{2f}g$，且两度量具有相同的无参数测地线，则 $f$ 在每个连通分支上恒定。反之，分支上常数倍不改变联络。

**证明。** 由度量相容和无挠性的唯一性，保角变化的联络差为
$$
 df(X)Y+df(Y)X-g(X,Y)\operatorname{grad}_g f.
$$
可直接核对：它对称，加入后对 $e^{2f}g$ 的协变导数恰抵消 $2df\otimes e^{2f}g$。若某点 $\operatorname{grad}_g f\ne0$，因 $n\ge2$ 可取非零 $v$ 与该梯度正交。此时差在 $(v,v)$ 上等于 $-g(v,v)\operatorname{grad}_g f$，非零且垂直于 $v$，违反定理 28.2 的切向条件。故 $df=0$。反向从同一个差公式即得。

须区分无参数测地线相同、仿射联络相同及度量相差常数倍这三个条件。例如平面上的常系数度量 $dx^2+dy^2$ 与 $4dx^2+dy^2$ 的 Christoffel 符号均为零，故两者具有同一仿射联络，但并不共形等价。

## 习题

<div data-mb-exercise="ch28-ex01">

在平面的标准基下，给定对称双线性映射 $A(e_1,e_1)=2e_1$、$A(e_2,e_2)=-4e_2$、$A(e_1,e_2)=-2e_1+e_2$。求相应的射影差一形式。若仅将 $A(e_1,e_2)$ 的 $e_1$ 系数改为 $-1$，所得联络是否仍射影等价？选取一个速度向量说明。

</div>

<div data-mb-exercise="ch28-ex02">

在 $\mathbb R^n$ 上取平坦联络 $\nabla$，以 $\psi=\lambda\,dx^1$（常数 $\lambda\ne0$）定义射影等价的联络 $\widehat\nabla$。沿 $\gamma(t)=(t,0,\dots,0)$ 求满足 $s(0)=0$、$s'(0)=1$ 的 $\widehat\nabla$ 仿射参数。该联络是否测地完备？

</div>

<div data-mb-exercise="ch28-ex03">

设连通流形上的两黎曼度量具有相同的无参数测地线及体积密度，证明其 Levi-Civita 联络相同。构造一个平面上的例子，其中体积密度和联络相同而度量不同。

</div>

<div data-mb-exercise="ch28-ex04">

在 $\mathbb R^2$ 的平坦联络上用 $\psi=x\,dy$ 构造一个射影等价的无挠联络。证明在任何非空开子集上，新的联络都不是某个正定度量的 Levi-Civita 联络。

</div>

<div data-mb-exercise="ch28-ex05">

在半平面 $x>-1$ 上取 $\Phi(x,y)=(x/(1+x),y/(1+x))$，令 $\widehat g$ 为欧氏度量经 $\Phi$ 的拉回，$g=dx^2+dy^2$。证明两者路线相同，计算 $\psi$，并在一点比较它们是否保角。

</div>
