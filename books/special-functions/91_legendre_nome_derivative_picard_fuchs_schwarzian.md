# 第九十一章 Legendre nome 导数、Picard–Fuchs 方程与 Schwarzian 逆坐标

上一章通过 theta 的算术几何平均证明了实 nome 反演关系。现在用第49章的 Legendre 互补恒等式求反演的精确导数，并借助完全积分的超几何微分方程理解复逆坐标。实积分关系将通过恒等定理产生整个上半平面上的模 lambda 导数；微分方程还说明不同解析延拓的逆分支为何由分式线性变换联系，而不是彼此毫无关系的函数。

## 91.1 互补积分比的精确微分

沿用参数 $m=k^2$ 以及 $\mathsf K(m),\mathsf E(m)$。这里用 $\dot{\mathsf K}$ 表示参数导数，避免把互补参数的函数和导数都写成 $K'$。第49章以模数微分得到的关系，换元 $m=k^2$ 后为
$$
\dot{\mathsf K}(m)=\frac{\mathsf E(m)-(1-m)\mathsf K(m)}{2m(1-m)},\qquad
\dot{\mathsf E}(m)=\frac{\mathsf E(m)-\mathsf K(m)}{2m}.
$$
Legendre 恒等式在参数记号下为
$$
\mathsf K(m)\mathsf E(1-m)+\mathsf E(m)\mathsf K(1-m)
-\mathsf K(m)\mathsf K(1-m)=\frac\pi2.
$$

设 $K=\mathsf K(m),K_c=\mathsf K(1-m)$，$E,E_c$ 类似，$T=K_c/K$。特别注意 $dK_c/dm=-\dot{\mathsf K}(1-m)$。商法则和上述导数给出
$$
\begin{aligned}
T'(m)
&=\frac{-\dot{\mathsf K}(1-m)K-K_c\dot{\mathsf K}(m)}{K^2}\\
&=-\frac{(E_c-mK_c)K+(E-(1-m)K)K_c}{2m(1-m)K^2}\\
&=-\frac{\pi}{4m(1-m)K^2}.
\end{aligned}
$$
最后一步是 Legendre 恒等式，既确定符号也确定常数。因为 $q(m)=e^{-\pi T(m)}$，立刻得到
$$
\frac{d\log q}{dm}=\frac{\pi^2}{4m(1-m)K^2}.
$$
这也重新验证 $q(m)$ 在 $(0,1)$ 严格递增。若把 $m$ 视为 $q\in(0,1)$ 的函数，
$$
q\frac{dm}{dq}=\frac4{\pi^2}m(1-m)\mathsf K(m)^2.
$$

## 91.2 模 lambda 的非消失导数

令 $m=\lambda(it)$，上一章给 $\mathsf K(m)=\frac\pi2\theta_3(it)^2$，且 $q=e^{-\pi t}$，因此实 nome 变量中
$$
q\frac{dm}{dq}=m(1-m)\theta_3(it)^4.
$$
对于 $\tau=it$，链式法则（$dq/dt=-\pi q$、$d\lambda(it)/dt=i\lambda'(it)$）给
$$
\lambda'(it)=\pi i\,\lambda(it)(1-\lambda(it))\theta_3(it)^4.
$$
由于两边都是整个上半平面的全纯函数（第88章），纯虚正轴有内点聚点，恒等定理给
$$
\boxed{\lambda'(\tau)=\pi i\,\lambda(\tau)(1-\lambda(\tau))\theta_3(\tau)^4.}
$$
这独立于第89章的几何分类证明了 $\lambda'$ 在上半平面从不为零，因为三个因子 $\lambda,1-\lambda,\theta_3$ 都不消失。亦可用四次恒等式将右端写作 $\pi i\,\theta_2^4\theta_4^4/\theta_3^4$。直接比较尖点首项 $\lambda\sim16q$，有 $\lambda'\sim16\pi i q$，确认这里是半周期 nome 而不是 $e^{2\pi i\tau}$。

## 91.3 完全积分的超几何方程

由二项式展开与 $\int_0^{\pi/2}\sin^{2n}\theta\,d\theta=(\pi/2)\binom{2n}{n}/4^n$（通过分部积分递推），当 $|m|<1$ 时
$$
\frac2\pi\mathsf K(m)=\sum_{n=0}^\infty c_nm^n,\qquad
c_n=\left(\frac{\binom{2n}{n}}{4^n}\right)^2.
$$
在紧子圆盘内，可逐项积分与微分。系数满足 $(n+1)^2 c_{n+1}=(n+1/2)^2c_n$，代入微分式验证
$$
m(1-m)y''+(1-2m)y'-\frac14 y=0.
$$
这就是参数 $(1/2,1/2;1)$ 的 Gauss 超几何方程，亦可称为完全椭圆积分的 Picard–Fuchs 方程。因为在 $0<m<1$ 有解析积分表示，方程在整段成立。替换 $m\mapsto1-m$ 时一阶导数反号，系数 $1-2m$ 同时反号，所以 $K_c$ 是同一方程的第二个实解析解。由 91.1 的严格非零商导数，它与 $K$ 线性无关。

把方程化为标准形 $y''+p(m)y'+r(m)y=0$，这里
$$
p(m)=\frac{1-2m}{m(1-m)}=\frac1m-\frac1{1-m},\qquad
r(m)=-\frac1{4m(1-m)}.
$$
Wronskian $W=K K_c'-K'K_c$（这里两个撇号都是参数微分）满足 $W'=-pW$，也由 $W/K^2=T'$ 直接给出
$$
W(m)=-\frac{\pi}{4m(1-m)}.
$$
这验证了 Abel Wronskian 公式的具体归一化。微分方程只确定 $W$ 至一个常因子，Legendre 恒等式才固定该因子。

## 91.4 商解的 Schwarzian 导数

若 $y_0,y_1$ 为区域内标准二阶方程的独立全纯解，在 $y_0\ne0$ 的局部开集令 $w=y_1/y_0$。Wronskian $W$ 非零且 $w'=W/y_0^2\ne0$，从 $W'/W=-p$ 得
$$
\frac{w''}{w'}=-p-2\frac{y_0'}{y_0}.
$$
Schwarzian 定义为
$$
\{w,m\}=\frac{w'''}{w'}-\frac32\left(\frac{w''}{w'}\right)^2
=\left(\frac{w''}{w'}\right)'-\frac12\left(\frac{w''}{w'}\right)^2.
$$
将上式代入，并用 $(y_0'/y_0)'=-p(y_0'/y_0)-r-(y_0'/y_0)^2$，所有关于 $y_0'/y_0$ 的项消去，得到
$$
\{w,m\}=2r-p'-\frac12p^2 .
$$
应用于 $w=\tau(m)=iK_c/K$ 的局部解析延拓（在实 $m\in(0,1)$ 对应上一章逆坐标），代入 91.3 的 $p,r$ 整理：
$$
\boxed{\{\tau,m\}=\frac{1-m+m^2}{2m^2(1-m)^2}.}
$$
这里可逐项化简：$-p'=1/m^2+1/(1-m)^2$，$-\tfrac12p^2=-1/(2m^2)-1/(2(1-m)^2)+1/(m(1-m))$，而 $2r=-1/(2m(1-m))$。合并通分即得。右端只在三个尖点值 $0,1,\infty$ 处有奇性（无穷处以坐标变换理解）。

## 91.5 λ 的 Schwarzian 方程与分支自由度

对局部可逆函数，直接展开链式微分得到 $\{f\circ g,x\}=\{f,g(x)\}g'(x)^2+\{g,x\}$。例如，先写 $(f\circ g)''/(f\circ g)'=(f''/f')\circ g\cdot g'+g''/g'$；求导减去其平方的一半，交叉项相消便是该式。将 $f=\tau(m)$、$g=\lambda(\tau)$ 作为局部互逆，左端是恒等函数的 Schwarzian（零），因此
$$
\{\lambda,\tau\}+
\frac{1-\lambda+\lambda^2}{2\lambda^2(1-\lambda)^2}(\lambda')^2=0.
$$
这个方程先在纯虚正轴附近由局部反演成立，但各项在整个上半平面全纯（由上一节 $\lambda'\ne0$、$\lambda\notin\{0,1\}$），恒等定理给全域成立。

换一组独立解 $z_0=ay_0+by_1,z_1=cy_0+dy_1$，其中 $ad-bc\ne0$，其商为 $(c+dw)/(a+bw)$；所以方程的商解自然只确定至分式线性变换。这解释了逆坐标出现解析延拓分支的方式，但并不靠 Schwarzian 方程单独识别所有整数模群元素。由第89章的轨道分类可知，实际 $\lambda$ 的逆在同一个 $m$ 上的值恰构成 $\Gamma(2)$ 轨道；两套说明结合起来既有局部微分关系，也有全局轨道判据。

## 习题

<div data-mb-exercise="ch91-ex01">

利用 Legendre 互补恒等式严格推导 $T'(m)$ 与 $d\log q/dm$，注意互补参数的导数符号。

</div>
<div data-mb-exercise="ch91-ex02">

从实 nome 微分关系证明模 $\lambda$ 的复导数公式，并解释其在整个上半平面非消失的理由。

</div>
<div data-mb-exercise="ch91-ex03">

由 $\mathsf K$ 的积分展开计算超几何系数递推、微分方程及互补解的 Wronskian 常数。

</div>
<div data-mb-exercise="ch91-ex04">

对一般标准二阶齐次方程证明独立解之商的 Schwarzian 公式，并化简本章的有理系数。

</div>
<div data-mb-exercise="ch91-ex05">

证明 Schwarzian 的链式法则及局部反演公式，用它推出 $\lambda$ 的方程；同时说明更换解基为何产生分式线性变换。

</div>

[本章习题解答](SOLUTIONS.md#第九十一章)
