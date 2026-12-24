# 第二十一章　牢固非扩张的更新，何时真是一条近端映射

预解可以让一个迭代稳定地向前，却未必在最小化某个凸目标。第一眼看，两种更新很像：都可能把距离缩小，也都能写成一个隐式关系。要分辨它们，可以先问一个局部问题：光滑更新的 Jacobian 有没有隐藏的旋转？然后还要证明没有旋转的情形确实对应一个全局凸目标，而不是只凭混合偏导作类比。

## 21.1　先把待检验的算子图写出来

设 $T:H\to H$ 在实 Hilbert 空间上定义于全空间。把输入 $x$ 分解成输出 $p=T x$ 与残差 $x-p$，定义关系
$$
\operatorname{gra}A_T=\{(T x,x-T x):x\in H\}.
\tag{21.1}
$$
这不要求 $T$ 可逆，两个不同输入可产生同一个 $p$ 与不同残差。牢固非扩张性指
$$
\|T x-T y\|^2\le\langle T x-T y,x-y\rangle,\qquad x,y\in H.
\tag{21.2}
$$

**命题 21.1（近端判别的图版本）。** $T$ 满足式（21.2）恰当 $A_T$ 单调；此时 $A_T$ 极大单调。进一步，$T$ 是某个闭适当凸函数的单位步长近端映射，当且仅当 $A_T$ 循环单调。

**证明。** 两个图点的单调内积正是 $\langle T x-T y,x-y\rangle-\|T x-T y\|^2$，故第一条等价成立。由式（21.1），每个 $x$ 可写为一个图点的两分量之和，所以 $I+A_T$ 满射。第 4 章的 Minty 定理给出所需极大性，并给 $T=(I+A_T)^{-1}$。

若 $T=\operatorname{prox}_f$，近端点刻画给 $A_T\subseteq\partial f$。反过来，对 $(p,u)\in\operatorname{gra}\partial f$，取 $x=p+u$，同一刻画给 $T x=p$，所以 $A_T=\partial f$，必循环单调。若 $A_T$ 循环单调，它先是极大单调，再由上一章路径构造有 $A_T\subseteq\partial F$。因为 $\partial F$ 单调，极大性迫使等号成立；故 $T=(I+\partial F)^{-1}=\operatorname{prox}_F$。

因此「牢固」和「近端」不是两个名字指同一个性质。前者约束两份输入，后者还约束所有闭路上的输出与残差。

## 21.2　光滑时，局部对称性填上最后一块条件

**定理 21.2（光滑近端映射的精确判据）。** 设 $T:\mathbb R^d\to\mathbb R^d$ 为 $C^1$ 映射。则以下三条等价：
1. $T=\operatorname{prox}_f$，其中 $f$ 是某个闭适当凸函数。
2. $T$ 牢固非扩张，且 $D T(x)$ 在每个 $x$ 都对称。
3. $D T(x)$ 在每个 $x$ 都是对称矩阵，全部特征值都属于 $[0,1]$。

**证明。** $(1)\Rightarrow(2)$：前一命题给牢固非扩张。由 [第 8 章](08_moreau_envelope_and_yosida_gradient.md) 的梯度公式，设 $e_f$ 为单位步长 Moreau 包络，则 $T=\nabla(\tfrac12\|\cdot\|^2-e_f)$。因为 $T$ 是 $C^1$，括号里的势有连续二阶导数，其 Hessian 对称。

$(2)\Rightarrow(3)$：在式（21.2）令 $y=x+th$，除以 $t^2$ 后令 $t\to0$，得 $\|D T(x)h\|^2\le\langle D T(x)h,h\rangle$。对对称矩阵的任一特征向量，这变成特征值 $\tau$ 满足 $\tau^2\le\tau$，即 $0\le\tau\le1$。

$(3)\Rightarrow(1)$：先实际构造出 $T$ 的势，令
$$
\varphi(x)=\int_0^1\langle T(tx),x\rangle\,dt.
\tag{21.3}
$$
对方向 $h$ 微分并使用 $D T$ 对称，可把被积导数写成 $\langle T(tx)+tD T(tx)x,h\rangle$。括号正好是 $tT(tx)$ 对 $t$ 的导数，所以积分等于 $\langle T(x),h\rangle$。因而 $\nabla\varphi=T$，且其 Hessian 介于 $0$ 与 $I$，由沿线段积分知 $\varphi$ 凸并满足
$$
\varphi(x+h)\le\varphi(x)+\langle T(x),h\rangle+\tfrac12\|h\|^2.
\tag{21.4}
$$
下面还须构造**被近端化的函数**，它一般不是 $\varphi$ 本身。记 $\varphi^*(q)=\sup_z(\langle q,z\rangle-\varphi(z))$。若 $p=T x$，由凸性 $\varphi^*(p)=\langle p,x\rangle-\varphi(x)$，且在求 $\varphi^*(q)$ 时试取 $z=x+q-p$，由式（21.4）得到
$$
\varphi^*(q)\ \ge\ \varphi^*(p)+\langle x,q-p\rangle+\tfrac12\|q-p\|^2 .
\tag{21.5}
$$
于是 $G=\varphi^*-\tfrac12\|\cdot\|^2$ 在每个输出 $p=T x$ 上有限，且
$$
G(q)\ge G(p)+\langle x-p,q-p\rangle .
\tag{21.6}
$$
在一个 $A_T$ 的闭路上，各个 $p$ 都是这种输出，故沿闭路相加式（21.6）可得循环单调性。由命题 21.1，$T$ 确为所求近端映射。这个论证不需要先声称在整个空间上两个凸函数的差仍凸。

证明指出必要的两道门槛。仅有对称性，不会阻止某个方向上的特征值超过一；仅有牢固非扩张，也不会排除一个小旋转。还要留意，定理为 $C^1$ 映射给出了导数判据，并未要求每一个近端映射都光滑。

## 21.3　在线性情况下可以把目标写得很具体

**推论 21.3（仿射近端映射）。** 令 $T(x)=M x+b$，则它是近端映射，当且仅当 $M=M^\top$ 且 $0\preceq M\preceq I$。在 $M$ 的正交本征坐标里，写各特征值为 $\tau_i$、位移为 $b_i$，一个可取的目标是
$$
f(p)=
\sum_{\tau_i>0}\left[
 \frac{1}{2}(\tau_i^{-1}-1)p_i^2-\frac{b_i}{\tau_i}p_i
 \right]
+\iota_{\{p_i=b_i\ \text{对所有 }\tau_i=0\}}(p),
\tag{21.7}
$$
其中 $\iota_C$ 在 $C$ 上为零、在 $C$ 外为 $+\infty$。

**证明。** 判据由定理 21.2 直接得到。公式中的二次系数非负，约束为闭仿射集，故 $f$ 闭适当且凸。加入二次搬移代价后，各坐标独立：$\tau_i>0$ 时一阶条件是 $p_i/\tau_i-b_i/\tau_i-x_i=0$，所以 $p_i=\tau_i x_i+b_i$；$\tau_i=0$ 时约束强制 $p_i=b_i$。这恰还原 $T$。

$\tau=1$ 的方向可以对应一个线性代价，不必对应零代价；$\tau=0$ 的方向则应当写成硬约束，不能在二次系数里除以这个零。

## 习题

[本章习题解答](SOLUTIONS.md#第二十一章)

<div data-mb-exercise="ch21-ex01">

**练习 21.1。** 求三维映射 $T(x_1,x_2,x_3)=(x_1/2+1,2,x_3-1)$ 的一个闭适当凸目标，并逐坐标验算它的近端步。

</div>

<div data-mb-exercise="ch21-ex02">

**练习 21.2。** 在二维令 $T=\tfrac12 I+\tfrac14 R$，其中 $R$ 为逆时针直角旋转。直接验证它牢固非扩张，再判断它是否能是近端映射。

</div>

<div data-mb-exercise="ch21-ex03">

**练习 21.3。** 对 $T(x)=\operatorname{sgn}(x)\max\{|x|-1,0\}$，即使它在 $\pm1$ 处不可微，也找出一个凸目标并验证其近端刻画。

</div>

<div data-mb-exercise="ch21-ex04">

**练习 21.4。** 对一维 $T(x)=\arctan x$，先用导数判据验证它是近端映射，再反用 $p=T x$ 时的最优性关系，在 $(-\pi/2,\pi/2)$ 上构造一个具体目标并延拓为闭适当凸函数。

</div>

<div data-mb-exercise="ch21-ex05">

**练习 21.5。** 若 $T$ 满足定理 21.2，证明 $I-T$ 同样满足判据。若 $T=\operatorname{prox}_f$，利用共轭函数的次梯度关系说明 $I-T=\operatorname{prox}_{f^*}$，并对 $T(x)=\min\{1,\max\{-1,x\}\}$ 直接核对该恒等式（这最后一个映射不必可微）。

</div>
