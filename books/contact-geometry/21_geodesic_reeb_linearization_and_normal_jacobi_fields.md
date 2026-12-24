# 第二十一章　闭测地线旁的两种微扰，怎样变成一张返回矩阵

第六章说明单位余切球面上的 Reeb 流就是单位速测地流。看一条闭测地线，长度只告诉我们多久回到同一点与同一方向；要知道旁边的轨道怎样走，还须把初始位置和方向分别扰动一点。曲面上，去掉沿原测地线向前移一小段这个平凡方向，恰好剩下一个法向位移和一个法向速度。这两数满足同一个二阶方程。我们将明确它们如何组成接触平面、怎样由曲率带着走一圈，以及为什么这个矩阵与在横截面上真正计算的返回导数相同。

## 21.1 位置与速度在接触平面里如何配对

设 $Q$ 为定向黎曼曲面，度量 $g$，用度量对偶把单位余切球面识别为单位切丛 $SQ$。记其投影为 $\operatorname{pr}:SQ\to Q$，在 $(q,v)$ 处的典范限制为
$$
\alpha_{(q,v)}(\Xi)=g(v,d\operatorname{pr}\,\Xi).
$$
对一条切丛曲线 $(q(s),v(s))$，它在 $s=0$ 的切向量 $\Xi$ 用两个底空间向量来表示：
$$
Y=q'(0),\qquad Z=\nabla_s v(s)|_{s=0}.
$$
Levi–Civita 联络将这对数据与切向量一一对应：在坐标中 $Z$ 由 $v'(0)$ 加上线性于 $Y$ 的联络项得到，故能互相恢复。单位长度条件是 $g(v,Z)=0$。反过来，任给这样的 $Y,Z$，可沿一条初速度为 $Y$ 的底曲线平行移动 $v+sZ$ 再单位化，得到所需切向量。

令 $\xi=\ker\alpha$。对 $\Xi\in\xi$，还有 $g(v,Y)=0$，故 $Y,Z$ 都是同一个法向单位向量 $n$ 的倍数。取 $n$ 为 $v$ 在定向切平面上正向转四分之一圈，写 $Y=a n,\ Z=b n$。在 $q$ 取正规坐标，$g$ 在该点是单位阵、一阶导数为零，联络系数也为零。由第六章 $d\alpha$ 来自 $d\theta=\sum_i dp_i\wedge dq^i$，两组变化量的配对为
$$
d\alpha(\Xi,\widetilde\Xi)
=g(Z,\widetilde Y)-g(\widetilde Z,Y)
=b\widetilde a-a\widetilde b .
\tag{21.1}
$$
所以在 $(a,b)$ 的次序下，接触平面的辛形式取的是 $db\wedge da$。沿流向推一小段原轨道只改变 $Y$ 的切向分量，它没有进入这对坐标。

## 21.2 法 Jacobi 方程就是接触线性流

**命题 21.1（线性流的标量方程）。** 沿单位速测地线 $\gamma(t)$，令 $\kappa(t)$ 为其上高斯曲率，记 $n(t)$ 为速度正向转四分之一圈后的向量。对接触方向的初值 $(a,b)$，测地 Reeb 流的微分在时刻 $t$ 由 $(y(t),y'(t))$ 表出，其中
$$
y''+\kappa(t)y=0,\qquad y(0)=a,\quad y'(0)=b .
\tag{21.2}
$$

**证明。** 取一族单位速测地线 $\gamma_s(t)$，其初始数据穿过给定的接触方向。写 $\mathcal Y(t)=\partial_s\gamma_s(t)|_{s=0}$、$T=\dot\gamma$，采用 $R(X_1,X_2)W=\nabla_{X_1}\nabla_{X_2}W-\nabla_{X_2}\nabla_{X_1}W-\nabla_{[X_1,X_2]}W$。在参数曲面上，$\nabla_s\partial_t\gamma_s=\nabla_t\partial_s\gamma_s$，这是联络无挠。再对测地方程 $\nabla_t\partial_t\gamma_s=0$ 求 $s$ 导数，交换协变导数即得
$$
\nabla_t^2\mathcal Y+R(\mathcal Y,T)T=0.
$$
由于 $T$ 平行，曲率项与 $T$ 正交，$\langle\mathcal Y,T\rangle''=0$。其初值与初导数分别为 $g(Y,v),g(Z,v)$，两者在接触方向都为零，所以变化一直垂直于 $T$。定向的正向法向 $n(t)$ 平行：平行移动保持度量和定向，又已经保持 $T$。曲面曲率的定义给 $R(n,T)T=\kappa n$，于是将 $\mathcal Y=yn$ 代入得到（21.2）。流在时刻 $t$ 的位置与速度的变化是 $(\mathcal Y,\nabla_t\mathcal Y)$，正好是 $(y,y')$。

令 $U,V$ 是（21.2）的两支解，初值分别为 $(1,0),(0,1)$，并写
$$
\Phi(t)=\begin{pmatrix}U(t)&V(t)\\ U'(t)&V'(t)\end{pmatrix}.
$$
Wronskian $UV'-U'V$ 的导数为 $UV''-U''V=0$，初始值为一。因此 $\det\Phi(t)=1$，与接触流保持（21.1）的结论吻合。

## 21.3 回到同一个点后，截面额外产生哪一项

设 $\gamma$ 是首尾位置、速度都相同的闭测地线，周期（也即长度）为 $L>0$。$n(L)=n(0)$，因此沿轨道的接触线性返回矩阵恰为 $M_\gamma=\Phi(L)$。如果选一张穿过该点并横截 Reeb 流的局部曲面 $S$，记 $\phi_t$ 为流、$\tau$ 为选定的局部返回时间，返回映射是 $P(z)=\phi_{\tau(z)}(z)$。在周期点 $z_0$，链式法则给
$$
dP(\Xi)=d\phi_L(\Xi)+R_\alpha(z_0)\,d\tau(\Xi).
$$
沿 Reeb 线把 $T_{z_0}S$ 投到 $\xi_{z_0}$ 是同维同构。第二项被投影消去；第一项的投影相容于 $d\phi_L$，因为 Reeb 流既保持自身方向也保持 $\alpha$。故 $dP$ 与 $M_\gamma$ 共轭，而不是把返回时间梯度附加到二维 Jacobi 矩阵里。

闭轨道非退化，指 $M_\gamma$ 没有特征值一。由 $\det M_\gamma=1$，等价于 $\operatorname{tr} M_\gamma\ne2$，等价于不存在非零的 $L$ 周期法 Jacobi 解。周期性要求 $y,y'$ 都在两端配上。相比之下，起点和终点共轭只要求有非零解满足 $y(0)=y(L)=0$；它不要求两端导数相同。法 Jacobi 方程与闭测地线的现代研究背景可对读 [Contreras 与 Oliveira 的原始论文](https://arxiv.org/abs/2205.14848)；这里从接触坐标直接推出局部返回的结论。

## 习题

[查看本章题解](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 取正规坐标，使曲面上一点处的单位速度向量为 $v=(1,0)$。写出接触平面上两条基变化 $(Y,Z)$，并验证它们按（21.1）配对的符号。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 取任意单位速测地线族的变分，不先要求初始方向在接触平面。证明 Jacobi 场的切向系数为常数，说明这一项怎样对应原测地线的时间平移。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 在平直环面上取长度 $L$ 的一条闭测地线。直接求返回矩阵，分别判定它是否非退化，以及任意正长度的两端是否共轭。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 若闭轨道返回矩阵的特征值为 $e^{i\theta},e^{-i\theta}$，且 $\theta\notin\pi\mathbb Z$，给出第 $k$ 次遍历退化的充要条件。若两特征值改为 $\lambda,\lambda^{-1}$、$|\lambda|>1$，结果怎样？

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 设曲率系数 $\kappa(t)$ 为 $L$ 周期。证明从同一轨道的时间 $t_0$ 改为起点时，一圈返回矩阵为 $\Phi(t_0)\Phi(L)\Phi(t_0)^{-1}$，所以迹与特征值不变。

</div>
