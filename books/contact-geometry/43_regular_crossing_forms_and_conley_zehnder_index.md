# 第四十三章　一条辛返回路径绕过多少次恒等方向，怎样把交叉变成整数指数

上一章计算了 Reeb 流在周期末端的线性返回特征值。这个数据决定末端是否存在固定方向，却不告诉我们在返回过程中横向向量已经旋转了多少圈。若要辨认一条轨道的迭代，必须保留整个辛路径而非仅保存末端矩阵。Conley–Zehnder 指数正是对这种路径的整数计数。我们先在所有交叉均正则的路径上，通过一个由辛形式和瞬时速度直接构造的二次型，把平面旋转和伸缩的差别算清楚，再把这一计算用于接触轨道中的平凡化选择。

## 43.1 固定向量交叉与对称形式

取 $\mathbb R^{2n}=\mathbb C^n$，辛形式为 $\omega=\sum_jdx_j\wedge dy_j$，$J$ 为乘 $i$ 的标准复结构。因此 $\omega(v,Jv)=\|v\|^2$。记 $\operatorname{Sp}(2n,\mathbb R)$ 为保持 $\omega$ 的实线性同构群。给定一条 $C^1$ 路径 $\Psi:[0,T]\to\operatorname{Sp}(2n,\mathbb R)$，满足 $\Psi(0)=I$ 和 $\det(\Psi(T)-I)\ne0$。

若 $\ker(\Psi(t)-I)\ne0$，称 $t$ 为交叉时刻，记该时刻的交叉空间为 $K_t=\ker(\Psi(t)-I)$。定义

$$
 A(t)=\dot\Psi(t)\Psi(t)^{-1},\qquad
 \Gamma_t(v,w)=\omega(v,A(t)w),\qquad v,w\in K_t.
 \tag{43.1}
$$

**命题 43.1（交叉形式的对称性）。** $\Gamma_t$ 是实对称双线性形式。

**证明。** 对 $\omega(\Psi(t)x,\Psi(t)y)=\omega(x,y)$ 求导，把 $\Psi(t)x,\Psi(t)y$ 改记为 $v,w$，得
$\omega(A(t)v,w)+\omega(v,A(t)w)=0$。由 $\omega$ 的交替性，$\omega(v,A(t)w)=\omega(w,A(t)v)$。限制在 $K_t$ 上即得结果。证毕。

当 $\Gamma_t$ 在 $K_t$ 上非退化时，称该交叉正则。记其符号差 $\operatorname{sgn}\Gamma_t$ 为正特征值个数减负特征值个数。虽然可取任一正定内积把它写成矩阵，这个符号差由 Sylvester 惯性定律与坐标选择无关。

正则交叉是孤立的。为看清这点，取 $M(t)=\Psi(t)-I$，$K=K_{t_0}$。对 $w\in K$ 和任意 $v$，因 $\Psi(t_0)^{-1}w=w$，

$$
 \omega(w,M(t_0)v)=\omega(\Psi(t_0)^{-1}w,v)-\omega(w,v)=0.
$$

所以 $\operatorname{im}M(t_0)\subset K^\omega$，两边由维数公式相等。于是商映射 $\dot M(t_0):K\to\mathbb R^{2n}/\operatorname{im}M(t_0)$ 在用 $\omega$ 与 $K^*$ 配对时代表 $\Gamma_{t_0}$，非退化恰保证此映射为同构（利用 $\Psi(t_0)^{-1}|_K=I$）。选择定义域和像的互补分解，$M(t)$ 的可逆块在 $t_0$ 附近仍可逆；消去该块后的 Schur 补在 $t_0$ 为零，一阶导数是刚得到的同构。因此 Schur 补等于 $(t-t_0)$ 乘趋于可逆矩阵的矩阵，附近除 $t_0$ 外可逆。端点 $0$ 亦可用单侧导数同样处理。若所有交叉正则、末端非退化，紧区间上交叉时刻只有有限个。

## 43.2 正则交叉的 Conley–Zehnder 公式

对上述起于恒等且末端非退化、所有交叉均正则的辛路径，本章使用 Conley–Zehnder 指数的标准正则交叉归一化：

$$
 \mu_{\rm CZ}(\Psi)=\frac12\operatorname{sgn}\Gamma_0+
 \sum_{0<t<T,\ \det(\Psi(t)-I)=0}\operatorname{sgn}\Gamma_t .
 \tag{43.2}
$$

零时刻的交叉空间为整个偶维空间，且 $\Gamma_0$ 非退化，所以其符号差为偶数。内部时刻计完整符号差，末端不存在交叉，故 (43.2) 给出整数。一般定义可通过固定起点与非退化末端条件的同伦延拓；这里不使用该延拓定理，只计算满足 (43.2) 假设的路径。相反，若末端有固定方向，不能把末端直接忽略来声称获得普通的非退化 Conley–Zehnder 指数。

**命题 43.2（换常标架与直和）。** 若 $C$ 是固定辛同构，$\widetilde\Psi=C^{-1}\Psi C$ 与 $\Psi$ 的正则交叉指数相同。若两条路径都满足 (43.2) 的条件，则它们的辛直和也满足条件，并有

$$
 \mu_{\rm CZ}(\Psi_1\oplus\Psi_2)
 =\mu_{\rm CZ}(\Psi_1)+\mu_{\rm CZ}(\Psi_2).
 \tag{43.3}
$$

**证明。** 常共轭将交叉空间通过 $C$ 对应，$A$ 变成 $C^{-1}AC$，由 $C$ 的保辛性得到交叉形式的合同，符号差相同。对直和，交叉空间分解成各自的直和（若某分量此时不是交叉，其空间为零）；二次型亦为直和，因此仍非退化，符号差相加。末端及起点条件逐分量成立，将各项代入 (43.2) 即得。证毕。

更换随时间变化的标架并不是常共轭，$A$ 会多出标架速度项。下一节的旋转公式将显示这个区别。

## 43.3 平面旋转与双曲伸缩

令 $R(\vartheta)=e^{\vartheta J}$，在 $\mathbb R^2$ 上是逆时针旋转。取时间区间 $[0,1]$。

**定理 43.3（非整数圈旋转）。** 对实数 $\rho\notin\mathbb Z$，路径 $\Psi(t)=R(2\pi\rho t)$ 的指数是

$$
 \boxed{\mu_{\rm CZ}(\Psi)=2\lfloor\rho\rfloor+1.}
 \tag{43.4}
$$

**证明。** $A(t)=2\pi\rho J$，所以每次交叉的形式是 $2\pi\rho\langle v,w\rangle$。由于 $\rho$ 非整数，尤其非零，所有交叉正则且末端非退化。若 $\rho>0$，从零时刻出发贡献 $+1$，内部恰有 $\lfloor\rho\rfloor$ 次整圈各贡献 $+2$，得到 (43.4)。若 $\rho<0$，相应贡献为 $-1$ 和 $-2\lfloor-\rho\rfloor$，用非整数条件下 $\lfloor\rho\rfloor=-1-\lfloor-\rho\rfloor$ 化为同一式子。证毕。

**例题 43.4（正双曲与负双曲路径）。** 令 $D_\eta(t)=\operatorname{diag}(e^{\eta t},e^{-\eta t})$，其中 $\eta\ne0$。除零时刻外无特征值 $1$，而在零时刻 $\Gamma_0(v,v)=-2\eta xy$（$v=(x,y)$）；形式有一正一负方向，故指数为 $0$。

对于 $\Psi(t)=R(\pi t)D_\eta(t)$，假定 $0<\eta<\pi$。末端为 $\operatorname{diag}(-e^\eta,-e^{-\eta})$，是负双曲矩阵。它在零时刻的交叉形式为 $\pi(x^2+y^2)-2\eta xy$，正定。下面排除内部交叉。二维行列式为一的矩阵有特征值 $1$ 当且仅当迹等于 $2$，而此处迹为 $2\cos(\pi t)\cosh(\eta t)$。当 $0<t<1/2$，有

$$
 \frac d{dt}\log(\cos(\pi t)\cosh(\eta t))
 =-\pi\tan(\pi t)+\eta\tanh(\eta t)
 <-(\pi^2-\eta^2)t<0.
$$

这里 $\tan u>u$、$\tanh u<u$ 对正的相应自变量成立，由导数比较证明。由零时刻函数值为一知迹小于 $2$；当 $1/2\le t\le1$，余弦非正，迹更不可能为 $2$。所以该路径指数为 $+1$。这只计算所写的特定路径，并不宣称末端为负双曲矩阵的任意路径都有这个指数。

## 43.4 指数记录的不是末端角度

若 $\rho,\rho+k$ 仅相差整数 $k$，旋转路径的末端相同，(43.4) 却相差 $2k$。这种差别恰是路径所记录的额外旋转圈数。

再考虑两个旋转分量，$\Psi(t)=R(2\pi\rho_1t)\oplus R(2\pi\rho_2t)$，两 $\rho_j$ 均非整数。可能有内部交叉时刻重合，但正则性仍由直和保证，包括符号相反的两个块同时交叉。指数为

$$
 \mu_{\rm CZ}(\Psi)=2\lfloor\rho_1\rfloor+2\lfloor\rho_2\rfloor+2.
 \tag{43.5}
$$

重合时符号差可能恰好互相抵消；这不同于交叉空间为空。由此可知，对高维接触返回矩阵，只数末端特征值在单位圆内外无法恢复整数指数，而且从本章公式算指数还必须指定沿轨道的辛标架。

## 习题

<div data-mb-exercise="ch43-ex01">

**练习 43.1。** 对 $\rho=3/4,7/4,-5/4$ 的平面旋转路径分别列出内部交叉时刻及指数。

</div>

<div data-mb-exercise="ch43-ex02">

**练习 43.2。** 对 $D_\eta(t)$ 直接写出交叉形式的矩阵和特征值，并解释为何 $\eta$ 变号不改变其指数。

</div>

<div data-mb-exercise="ch43-ex03">

**练习 43.3。** 用正则交叉逐项计算 $R(3\pi t)\oplus R(-3\pi t)$ 的指数，指出内部重合交叉的符号差。

</div>

<div data-mb-exercise="ch43-ex04">

**练习 43.4。** 对非整数 $\rho$，把旋转路径用一个转过 $k$ 圈的移动标架 $C(t)=R(2\pi kt)$（$k\in\mathbb Z$）表示。求新路径 $C(t)^{-1}\Psi(t)$ 的指数，并解释末端矩阵为何不变。

</div>

<div data-mb-exercise="ch43-ex05">

**练习 43.5。** 计算 $\Psi(t)=R(-\pi t)D_\eta(t)$ 在 $0<\eta<\pi$ 时的指数。证明仍无内部交叉。

</div>
