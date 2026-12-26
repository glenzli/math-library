# 练习解答

## 第一章　选定同一个齐次代表

<div data-mb-solution="ppc01-negative-rescaling-solution" data-mb-for="ppc01-negative-rescaling">

**1.1　负倍数。** 记 $f=-e^s$。因例 1.4 中 $\Delta(v)=1$，缩放公式给出 $\Delta(\widehat v)=f^3=-e^{3s}$。它的实立方根为 $-e^s$，故 $\widehat v/\sqrt[3]{\Delta(\widehat v)}=v$。若把分母误取成正的 $e^s$，所得 $-v$ 的三列行列式为 $-1$。

</div>

<div data-mb-solution="ppc01-graph-inflection-solution" data-mb-for="ppc01-graph-inflection">

**1.2　浸入与不退化。** 三列组成的矩阵为
$$
\begin{pmatrix}
1&0&0\\
s&1&0\\
f(s)&f'(s)&f''(s)
\end{pmatrix},
$$
故 $\Delta(v)=f''(s)$。当 $f(s)=s^3$ 时，仿射参数曲线为 $(s,s^3)$，其速度在 $s=0$ 为 $(1,0)$，因此曲线在原点浸入，切线为横轴。此时 $\Delta(v)=6s$，不退化条件恰在 $s\ne0$ 处成立。任何新提升在原点附近都写成 $gv$，其中缩放函数 $g$ 光滑且非零，于是 $\Delta(gv)(0)=g(0)^3\Delta(v)(0)=0$。

</div>

<div data-mb-solution="ppc01-projective-chart-change-solution" data-mb-for="ppc01-projective-chart-change">

**1.3　交换齐次坐标。** 前两坐标交换贡献行列式因子 $-1$，第三坐标倍增贡献因子 $2$，所以 $\det G=-2$。由命题 1.2，像的规范提升为
$$
\frac{e^{-s/3}}{\sqrt[3]{-2}}\,(s,1,2e^s)^{\mathsf T}.
$$
常矩阵与求导可交换，因此它仍解 $y'''-\tfrac13y'-\tfrac{2}{27}y=0$。$s=0$ 时，像为 $[0:1:2]$。取第二分量非零的仿射图，使用坐标 $(X_0/X_1,X_2/X_1)=(s,2e^s)$，这两个坐标在原参数附近光滑。

</div>

<div data-mb-solution="ppc01-cubic-graph-ode-solution" data-mb-for="ppc01-cubic-graph-ode">

**1.4　三次图像的方程。** 图像行列式为 $6s$，故规范提升是
$$
y=6^{-1/3}\,(s^{-1/3},s^{2/3},s^{8/3})^{\mathsf T}.
$$
设 $p=A/s^2$、$q=B/s^3$。把 $s^\lambda$ 代入三阶方程，提出非零公因子 $s^{\lambda-3}$，余下 $\lambda(\lambda-1)(\lambda-2)+A\lambda+B$。所需三个根为 $-1/3,2/3,8/3$。展开乘积得
$$
(\lambda+1/3)(\lambda-2/3)(\lambda-8/3)
=\lambda^3-3\lambda^2+\tfrac23\lambda+\tfrac{16}{27}.
$$
三次、二次项已经匹配，一次项给出 $2+A=2/3$，常数项给出 $B=16/27$。所以 $p=-4/(3s^2)$、$q=16/(27s^3)$。这对系数使三个分量都满足方程，由定理 1.3 知它们正是规范提升的方程系数。

</div>

<div data-mb-solution="ppc01-quadratic-lift-solution" data-mb-for="ppc01-quadratic-lift">

**1.5　二次向量多项式。** 用列坐标写成
$$
\bigl(v,v',v''\bigr)
=(A,B,C)\begin{pmatrix}1&0&0\\s&1&0\\s^2&2s&2\end{pmatrix}.
$$
故 $\Delta(v)=2\det(A,B,C)$。若 $A,B,C$ 独立，该常数非零，规范提升为 $v/\sqrt[3]{2\det(A,B,C)}$。它的三阶导数为零，所以 $p=q=0$。取矩阵 $G=(A,B,2C)$，它可逆且把 $(1,s,s^2/2)^{\mathsf T}$ 送到 $v(s)$。若三向量相关，三列在每个参数处都落在同一个至多二维子空间，故 $[v(s)]$ 在有定义处都是退化的。

</div>

## 第二章　用三次微分识别二次曲线

<div data-mb-solution="ppc02-affine-parameter-solution" data-mb-for="ppc02-affine-parameter">

**2.1　匀速改标。** 此时 $\rho=a$、$\tau=0$。命题 2.1 和三次微分的换参律给出
$$
\widetilde y(t)=a^{-1}y(at+b),\quad
\widetilde p(t)=a^2p(at+b),\quad
\widetilde q(t)=a^3q(at+b),\quad
\widetilde W(t)=a^3W(at+b).
$$
当 $a<0$ 时，$a^3<0$，所以 $\widetilde W(t)$ 与 $W(at+b)$ 在同一点取相反符号。其三次微分同时在由 $ds=a\,dt$ 给出的余切基中换算。

</div>

<div data-mb-solution="ppc02-parabola-time-square-solution" data-mb-for="ppc02-parabola-time-square">

**2.2　平方走时。** 旧方程有 $p=q=0$。新参数给出 $\rho=2t$、$\tau=1/t$，从而
$$
\widetilde y=\bigl(1/(2t),t/2,t^3/4\bigr)^{\mathsf T},
\qquad \widetilde p=-3/t^2,\qquad\widetilde q=3/t^3.
$$
$\widetilde p'=6/t^3$，故 $\widetilde W=0$。直接代入时，作用在 $t^\lambda$ 上的标量算子给出
$$
\left(\frac{d^3}{dt^3}-\frac{3}{t^2}\frac{d}{dt}+\frac{3}{t^3}\right)t^\lambda
=t^{\lambda-3}\bigl(\lambda(\lambda-1)(\lambda-2)-3\lambda+3\bigr).
$$
括号分解为 $(\lambda+1)(\lambda-1)(\lambda-3)$，所以三个幂分量分别被消去。

</div>

<div data-mb-solution="ppc02-circle-products-solution" data-mb-for="ppc02-circle-products">

**2.3　圆与乘积解。** 取 $z_1=\cos(as)$、$z_2=\sin(as)$。它们解二阶方程，且在 $s=0$ 初值分别为 $(1,0)$ 和 $(0,a)$，线性独立。由倍角公式，
$$
1=z_1^2+z_2^2,\qquad
\cos(2as)=z_1^2-z_2^2,\qquad
\sin(2as)=2z_1z_2.
$$
反解可得两个平方分别为前两个函数的半和、半差，乘积为第三个函数的一半，所以是可逆线性组合。对 $v=(1,\cos(2as),\sin(2as))^{\mathsf T}$，行列式按首行展开为
$$
\det\begin{pmatrix}
-2a\sin(2as)&-4a^2\cos(2as)\\
2a\cos(2as)&-4a^2\sin(2as)
\end{pmatrix}=8a^3.
$$
故规范提升为 $v/(2a)$。三个分量都满足 $h_{sss}+4a^2h_s=0$，故 $p=4a^2$、$q=0$。齐次二次式为 $X_1^2+X_2^2-X_0^2$，它的对称矩阵可逆。

</div>

<div data-mb-solution="ppc02-isolated-vanishing-solution" data-mb-for="ppc02-isolated-vanishing">

**2.4　单点消失。** 记 $f=s^2/2+s^4$。因为 $f''=1+12s^2>0$，第一章的图像行列式处处非零。记 $G=\operatorname{diag}(1,-1,1)$，则 $\gamma(-s)=G\gamma(s)$。对左侧取 $s\mapsto-s$ 的换参，三次系数在参数 $s$ 处为 $-W(-s)$。对右侧，固定参数施加 $G$ 保持系数 $W(s)$。于是 $-W(-s)=W(s)$，特别地 $W(0)=0$。

若一个齐次二次式在原点附近整段消失，代入坐标就得到多项式恒等式
$$
A+Bs+Cs^2+D f+E s f+F f^2=0.
$$
由八次项系数得 $F=0$，再由五次项得 $E=0$，由四次项得 $D=0$。此时多项式只有 $A+Bs+Cs^2$，所以 $A=B=C=0$。因此这一点处的消失无法扩张为一个邻域中恒为零。

</div>

<div data-mb-solution="ppc02-cubic-normal-parameter-solution" data-mb-for="ppc02-cubic-normal-parameter">

**2.5　把非零三次微分的系数调为一。** 在给定区间内任取 $s_*$，定义
$$
\sigma(s)=\int_{s_*}^{s}\sqrt[3]{W(u)}\,du.
$$
$\sigma_s=\sqrt[3]{W}$ 光滑且符号恒定而非零，故 $\sigma$ 严格单调，在其像开区间上有光滑逆函数。按换参律，
$$
W_\sigma(\sigma(s))=\left(\frac{ds}{d\sigma}\right)^3W(s)=1.
$$
若另有坐标 $\widehat\sigma$ 也使系数为 $1$，由 $1=(d\sigma/d\widehat\sigma)^3$ 得 $d\sigma/d\widehat\sigma=1$。两坐标在连通区间上只差一个常数。当且仅当 $W>0$ 时，$\sigma_s>0$，新旧参数同向。

</div>
