# 第四章　状态用网格表示，控制在哪些点达到上限

一旦把状态方程写成线性方程组，似乎也该给每个控制节点配一个未知数。可是盒约束检测的是每个位置的用力，而一条分段直线可能在单元内部就碰到上限。本章保持整套原有控制约束，用两次有限元求解传递位移与伴随，再从离散伴随恢复逐点控制。这样既能算出单元内部的饱和位置，也能借助状态算子的二阶误差估计最优控制。最后把同一个小网格用于两种控制选择，比较它们各自得到的结果。

## 4.1 只离散状态与伴随

沿用前两章的实际载荷 $f+u$、目标 $y_d\in H$、参数 $\alpha>0$ 和盒控制集 $C=\{u\in H:\ell\leq u\leq r\text{ 几乎处处}\}$，其中 $f\in H$，$\ell,r\in L^\infty$ 且 $\ell\leq r$ 几乎处处。令

$$
y_h(u)=S_h(f+u),\qquad p_h(u)=S_h(y_h(u)-y_d),\qquad
J_h(u)=\frac12\|y_h(u)-y_d\|_H^2+\frac{\alpha}{2}\|u\|_H^2 .
$$

两次状态算子求解都在 $V_h$ 中完成。保持控制集 $C$，将最优控制从离散伴随恢复，这种做法称为**变分离散**。

**命题 4.1（离散最优性与盒投影）。** 存在唯一的 $u_h\in C$ 最小化 $J_h$，它满足

$$
(G_h(u_h),v-u_h)_H\geq0\quad(v\in C),\qquad
G_h(u)=\alpha u+p_h(u),\qquad
u_h=P_C(-p_h(u_h)/\alpha).
$$

反过来，对 $u_h\in C$，变分不等式和投影式的任一条都保证它是最优控制。

**证明。** 第一章定理 1.2 的强凸中点论证只需有界线性状态算子，故对 $S_h$ 和非空闭凸集 $C$ 给出唯一极小者。第三章已证明 $S_h$ 自伴。直接展开 $J_h(u+v)-J_h(u)$，用 $(y_h(u)-y_d,S_hv)_H=(p_h(u),v)_H$ 正好得到线性项 $(G_h(u),v)_H$，余项为 $(\|S_hv\|_H^2+\alpha\|v\|_H^2)/2$。可行线段上的单侧差商给出变分不等式，反向则由余项非负得到。用第二章命题 2.3 的盒投影判据，可将不等式换成逐点的截断公式。

对常数上下限，$-p_h/\alpha$ 在每个单元是一条直线。它与上下限的交点可能在单元内部，逐点截断后形成此处的折点，仍可以按公式计算控制对状态方程各个测试函数的载荷积分。

## 4.2 一致的状态算子误差给出控制的二阶界

记 $u_*$ 为连续最优控制，$y_*=S(f+u_*)$、$p_*=S(y_*-y_d)$，并令 $G(u)=\alpha u+S(S(f+u)-y_d)$。第三章中 $\|S-S_h\|_{H\to H}\leq B^2h^2$，且 $\|S_h\|_{H\to H}\leq1$。在固定的连续最优控制处，有

$$
\begin{aligned}
G(u_*)-G_h(u_*)
&=(S-S_h)(y_*-y_d)+S_h(S-S_h)(f+u_*),\\
\|G(u_*)-G_h(u_*)\|_H
&\leq B^2h^2\bigl(\|y_*-y_d\|_H+\|f+u_*\|_H\bigr).
\end{aligned}
$$

第一项固定状态偏差再改变伴随算子，第二项则来自先前离散状态在同一个控制下的误差。

**定理 4.2（控制、状态与伴随误差）。** 令 $D=\|y_*-y_d\|_H+\|f+u_*\|_H$。则

$$
\begin{aligned}
\|u_h-u_*\|_H&\leq B^2Dh^2/\alpha,\\
\|y_h(u_h)-y_*\|_H&\leq \|u_h-u_*\|_H+B^2h^2\|f+u_*\|_H,\\
\|p_h(u_h)-p_*\|_H&\leq \|u_h-u_*\|_H+B^2Dh^2 .
\end{aligned}
$$

**证明。** 写 $e=u_h-u_*$。离散变分不等式可取 $v=u_*$，连续变分不等式可取 $v=u_h$，因为两问题使用同一个 $C$。前者给 $(G_h(u_h),e)_H\leq0$，后者给 $(G(u_*),e)_H\geq0$。又由于 $S_h$ 自伴且 $G_h(u_h)-G_h(u_*)=\alpha e+S_h^2 e$，有

$$
\alpha\|e\|_H^2\leq(G_h(u_h)-G_h(u_*),e)_H
\leq(G(u_*)-G_h(u_*),e)_H.
$$

若 $e\ne0$，应用 Cauchy–Schwarz 后除以 $\|e\|_H$，再用上面的梯度误差界，得到第一式。$e=0$ 时它直接成立。对状态误差，插入 $y_h(u_*)$，前一段为 $S_he$，后一段为 $(S_h-S)(f+u_*)$。对伴随误差，插入 $p_h(u_*)$，前一段为 $S_h^2e$，后一段已经包含在 $G_h(u_*)-G(u_*)$ 中。用 $\|S_h\|_{H\to H}\leq1$ 可得剩余两式。

## 4.3 一个节点算出两个单元内部的饱和点

取 $c=f=0$、$\alpha=1$、$0\leq u\leq1$。网格为 $0,1/2,1$，唯一的内点帽函数记为 $\varphi(x)=2\min\{x,1-x\}$。由 $\mathfrak a(\varphi,\varphi)=4$，有 $S_hw=(w,\varphi)_H\varphi/4$，并且 $(\varphi,\varphi)_H=1/3$。

先选 $p_h=-2\varphi$，其逐点投影给 $u_h=\min\{1,2\varphi\}$。帽函数在左右两半上分别线性走过 $[0,1]$，变换变量给

$$
(u_h,\varphi)_H=\int_0^{1/2}2t^2\,dt+\int_{1/2}^1 t\,dt=\frac{11}{24},\qquad
y_h(u_h)=\frac{11}{96}\varphi .
$$

若取目标 $y_d=(24+11/96)\varphi$，那么 $S_h(y_h(u_h)-y_d)=S_h(-24\varphi)=-2\varphi$，确为先选的离散伴随。由命题 4.1，此 $u_h$ 是给定目标的唯一离散最优控制。上限恰在 $[1/4,3/4]$ 上达到。两处折点都在单元内部，因此 $u_h$ 不属于 $V_h$。

## 习题

<div data-mb-exercise="elliptic-control-04-01">

**4.1** 使用第 4.3 节的单内点网格，取 $c=f=0$、$C=H$、目标 $y_d=d\varphi$ 和任意 $\alpha>0$。求无约束的离散最优控制，并证明它在 $\varphi$ 的正交补上的分量为零。

</div>

<div data-mb-exercise="elliptic-control-04-02">

**4.2** 用第 4.3 节的数据，若另外要求 $u\in V_h$，求 $J_h$ 在 $C\cap V_h$ 上的最优控制。计算它与第 4.3 节的变分离散最优控制的 $H$ 距离。

</div>

<div data-mb-exercise="elliptic-control-04-03">

**4.3** 固定网格、系数、参数和盒约束，把数据 $(f,y_d)$ 换成 $(\widetilde f,\widetilde y_d)$。证明相应的两个离散最优控制满足

$$
\|u_h-\widetilde u_h\|_H
\leq\frac{\|S_h\|_{H\to H}^2\|f-\widetilde f\|_H+\|S_h\|_{H\to H}\|y_d-\widetilde y_d\|_H}{\alpha} .
$$

</div>

<div data-mb-exercise="elliptic-control-04-04">

**4.4** 从定理 4.2 出发，证明状态和伴随的能量误差分别满足

$$
\begin{aligned}
\|y_h(u_h)-y_*\|_{\mathfrak a}&\leq\|u_h-u_*\|_H+Bh\|f+u_*\|_H,\\
\|p_h(u_h)-p_*\|_{\mathfrak a}&\leq\|y_h(u_h)-y_*\|_H+Bh\|y_*-y_d\|_H.
\end{aligned}
$$

</div>

<div data-mb-exercise="elliptic-control-04-05">

**4.5** 设 $\gamma=\alpha/(\alpha+1)^2$，对任一可行的近似控制 $v\in C$ 定义 $T_hv=P_C(v-\gamma G_h(v))$。证明 $T_h$ 的 Lipschitz 常数至多 $q=\sqrt{1-\alpha^2/(\alpha+1)^2}$，并用 $\|v-T_hv\|_H$ 与定理 4.2 的界估计 $\|v-u_*\|_H$。

</div>
