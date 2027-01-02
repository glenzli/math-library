# 第一百四十八章 隐式 Euler 离散、非线性指数公式与能量耗散

上一章利用 Yosida 正则化常微分方程构造了极大单调演化的收缩半群。数值求解中可采用直接计算预解的隐式 Euler 时间离散。本章依据图的单调性证明离散插值与连续解之间的误差估计，并从强预解收敛推出半群在有界闭时间区间上的一致稳定性。对于凸次微分，还可建立离散能量耗散及连续演化变分不等式。

## 148.1 隐式 Euler 迭代与离散速度估计

仍设 $A$ 为实 Hilbert 空间上的极大单调关系，$J_h=(I+hA)^{-1}$。固定步长 $h>0$、初值 $x\in D(A)$，令
$$
x_0=x,\quad x_{k+1}=J_h x_k,\quad
a_{k+1}=(x_k-x_{k+1})/h\in A x_{k+1}.
$$
该迭代仅使用极大单调关系的预解，无须假定 $A$ 是次微分。取 $a_0\in A x$，令 $M=\|a_0\|$。对相邻图元素 $(x_{k+1},a_{k+1})$、$(x_k,a_k)$ 应用单调性，
$$
0\le\langle x_{k+1}-x_k,a_{k+1}-a_k\rangle
=-h\langle a_{k+1},a_{k+1}-a_k\rangle .
$$
因此 $\|a_{k+1}\|^2\le\langle a_{k+1},a_k\rangle\le\|a_{k+1}\|\|a_k\|$；若 $\|a_{k+1}\|=0$ 则所需估计平凡成立。于是 $\|a_{k+1}\|\le\|a_k\|\le M$，这对应于连续流速度范数的单调性。

定义分段线性插值 $U_h$ 满足 $U_h(kh)=x_k$，对每个整数 $k\ge0$，在 $t\in[kh,(k+1)h]$ 上
$$
U_h(t)=x_k-(t-kh)a_{k+1}.
$$
记分段常值图插值 $\overline U_h(t)=x_{k+1}$，$P_h(t)=a_{k+1}$（网格节点处的取值不影响几乎处处成立的关系）。则有 $U_h'=-P_h$ 几乎处处、$P_h\in A\overline U_h$，且
$$
\|U_h-\overline U_h\|\le hM,\qquad \|P_h\|\le M .
$$
由每一网格子区间的斜率范数上界 $M$，且线性插值在节点连续，$U_h$ 在全非负时间上为 $M$-Lipschitz。这里的 $P_h(t)$ 属于 $A\overline U_h(t)$，未必属于 $AU_h(t)$；例如在实直线上取 $A=I$、非零初值 $x$，有 $P_h(t)=x_{k+1}$，而在每个网格的内部 $U_h(t)\ne x_{k+1}$，因此应用图单调性时应采用右端点插值，而非分段线性插值。

## 148.2 时间离散误差与非线性指数公式

令 $u(t)=S(t)x$ 为第147章构造的强解、$p(t)=-u'(t)\in A u(t)$ 几乎处处。速度范数满足 $\|p(t)\|\le M$。由于绝对连续性，
$$
\begin{aligned}
\frac12\frac d{dt}\|U_h-u\|^2
&=-\langle U_h-u,P_h-p\rangle\\
&=-\langle\overline U_h-u,P_h-p\rangle
-\langle U_h-\overline U_h,P_h-p\rangle\\
&\le2hM^2 .
\end{aligned}
$$
第一项由单调性为非正项，第二项的绝对值由插值误差 $hM$ 与速度范数之和 $2M$ 之积控制。两轨道具有相同初值，积分得到
$$
\boxed{\|U_h(t)-S(t)x\|\le2M\sqrt{ht}\quad(t\ge0).}
$$
在 $t=nh$ 该估计即为预解迭代误差界。特别地，给定 $t>0$、取 $h=t/n$，
$$
\|(J_{t/n})^n x-S(t)x\|\le2Mt/\sqrt n.
$$
故得到非线性指数公式
$$
\boxed{S(t)x=\lim_{n\to\infty}(I+(t/n)A)^{-n}x.}
$$
负幂表示同一预解的 $n$ 次迭代复合，而非通常线性算子的代数幂。对于 $x\in D(A)$ 及 $T>0$，上述误差界给 $\sup_{0<t\le T}\|(J_{t/n})^nx-S(t)x\|\le2MT/\sqrt n$。在 $t=0$ 处约定该迭代为恒等映射，且 $S(0)x=x$，故指数公式在 $[0,T]$ 上一致成立。

对一般 $x\in X=\overline{D(A)}$，取 $x_m\in D(A)$ 逼近该初值。预解 $J_h$ 与连续半群均收缩，因此
$$
\|(J_{t/n})^nx-S(t)x\|
\le2\|x-x_m\|+\|(J_{t/n})^n x_m-S(t)x_m\|.
$$
先令 $m$ 足够大、再令 $n$ 足够大，得同样的紧时间一致极限。在一般初值下，这一证明不再给出依赖初点某个图值 $a\in Ax$ 的有限范数的数值 $n^{-1/2}$ 常数（若 $x\notin D(A)$，此类图值本来就不存在）。固定 $h$ 的线性插值也可按相同方式扩展误差收敛性：插值是相邻两个收缩迭代值的凸组合，对初值仍收缩。

## 148.3 强预解收敛下的半群稳定性

设 $A_j,A$ 都为同一实 Hilbert 空间上的极大单调关系，$J_h^j=(I+h A_j)^{-1}$、$J_h=(I+hA)^{-1}$。假设对每个 $h>0,z\in H$，
$$
J_h^j z\longrightarrow J_h z\quad\text{强收敛}.
$$
由第145章知，某个固定参数 $h$ 的强预解收敛蕴含全部正参数 $h$ 的强预解收敛；以下对全部正参数 $h$ 应用这一等价条件。设 $X_j=\overline{D(A_j)},X=\overline{D(A)}$，有 $x_j\in X_j,x\in X$ 且 $x_j\to x$。下证
$$
\boxed{\sup_{0\le t\le T}\|S_j(t)x_j-S(t)x\|\to0.}
$$
证明将通过图点恢复选取具有一致速度界的辅助初值，而不假定给定初值序列属于原定义域或具有一致图值界。

首先设 $x\in D(A)$ 并取 $a\in Ax$。令 $y_j=J_1^j(x+a),\,b_j=x+a-y_j$。由 $J_1(x+a)=x$ 及强预解收敛，$y_j\to x,b_j\to a$，并且 $b_j\in A_j y_j$。故各 $S_j(t)y_j$ 及对应 Euler 插值都有一致速度上界 $M_0$，可取 $M_0\ge\|a\|,\sup_j\|b_j\|$。

固定任意步长 $h>0$，对每个固定非负整数 $k$ 有
$$
(J_h^j)^k y_j\to J_h^k x .
$$
由预解的非扩张性及逐点强收敛，若 $z_j\to z$，则 $\|J_h^j z_j-J_hz\|\le\|z_j-z\|+\|J_h^jz-J_hz\|\to0$。由有限归纳可知对每个固定整数 $0\le k\le\lceil T/h\rceil$，网格值 $(J_h^j)^ky_j$ 强收敛于 $J_h^kx$。由网格点个数有限，最大节点误差趋零；线性插值误差在各时间段上不超过相邻两个节点误差的最大值，故 $\sup_{0\le t\le T}\|U_h^j(t)-U_h(t)\|\to0$。利用148.2节的统一误差估计及三角不等式，得
$$
\sup_{t\le T}\|S_j(t)y_j-S(t)x\|
\le 4M_0\sqrt{hT}+\sup_{t\le T}\|U_h^j(t)-U_h(t)\|.
$$
先令 $j\to\infty$，再令 $h\downarrow0$，右侧趋零。给定初值 $x_j$ 可与 $y_j$ 比较，$\sup_t\|S_j(t)x_j-S_j(t)y_j\|\le\|x_j-y_j\|\to0$。

对任意 $x\in X$，取 $z_m\in D(A)$ 逼近 $x$，任取 $a_m\in Az_m$ 并定义 $y_j^{(m)}=J_1^j(z_m+a_m)$，其强收敛于 $z_m$。对固定 $m$，由上述论证有 $S_j(t)y_j^{(m)}\to S(t)z_m$ 在 $[0,T]$ 上一致成立。由两半群收缩，
$$
\limsup_j\sup_{t\le T}\|S_j(t)x_j-S(t)x\|
\le2\|x-z_m\|\to0 .
$$
所以稳定性成立。此结果允许各算子的定义域闭包不同，但初值须属于各自半群的定义域。对于第146章 Mosco 收敛的凸函数族，次微分的强预解收敛由第146章保证，因而相应梯度流也具有有界闭时间区间上的一致稳定性。

## 148.4 凸次微分情形的离散与连续耗散

设 $A=\partial\phi$，$\phi:H\to(-\infty,+\infty]$ 为正常、下半连续、凸函数。对于 $x\in D(\partial\phi)$，由第141章知，$J_hx$ 为 $\phi(v)+\|v-x\|^2/(2h)$ 的唯一极小点。因 $a_{k+1}\in\partial\phi(x_{k+1})$，对任意具有有限值 $\phi(v)$ 的比较点，由次梯度不等式得
$$
\phi(x_{k+1})-\phi(v)\le\langle a_{k+1},x_{k+1}-v\rangle .
$$
两端乘以 $h$，代入 $ha_{k+1}=x_k-x_{k+1}$ 并展开平方范数，得离散演化变分不等式
$$
\frac12\|x_{k+1}-v\|^2-\frac12\|x_k-v\|^2
+\frac12\|x_{k+1}-x_k\|^2+h(\phi(x_{k+1})-\phi(v))\le0.
$$
特别地，取 $v=x_k$，有离散能量耗散不等式
$$
\phi(x_{k+1})+h\|a_{k+1}\|^2\le\phi(x_k).
$$
求和至第 $n$ 步，
$$
\phi(x_n)+h\sum_{k=1}^n\|a_k\|^2\le\phi(x).
$$

对于连续强解 $u(t)=S(t)x$，$p(t)=-u'(t)\in\partial\phi(u(t))$ 几乎处处，由相应的次梯度不等式得
$$
\boxed{\frac12\frac d{dt}\|u(t)-v\|^2+\phi(u(t))\le\phi(v)\quad\text{a.e. }t>0.}
$$
此为连续演化变分不等式（EVI）。为从离散耗散推出连续耗散，固定 $T>0$，令 $h=T/n$。由时间离散误差，$U_h\to u$ 于 $C([0,T];H)$，且 $x_n=U_h(T)\to u(T)$。由速度界，$\|U_h'\|_{L^2}^2\le TM^2$。取 $\int_0^T\|U_h'\|^2$ 趋其下极限的子列，再由有界性提取弱收敛子列 $U_h'\rightharpoonup v$ 于 $L^2(0,T;H)$。测试分布导数（或对每个 $t$ 使用积分算子的有界线性性）得 $v=u'$。由平方范数的弱下半连续性，并由每段 $U_h'=-a_{k+1}$ 得
$$
\int_0^T\|u'(t)\|^2dt\le\liminf_{n\to\infty}h\sum_{k=1}^n\|a_k\|^2 .
$$
另一方面，由下半连续性知 $\phi(u(T))\le\liminf_n\phi(x_n)$。由于 $\phi$ 正常且 $x_n\to u(T)$，后一项下极限不为负无穷；此外 $\phi(x_n)\le\phi(x)<\infty$，同时速度平方积分非负且由上界控制。故两个下极限可相加，并由离散能量耗散不等式得 $\phi(u(T))+\int_0^T\|u'\|^2\le\liminf_n[\phi(x_n)+h\sum_{k=1}^n\|a_k\|^2]\le\phi(x)$，即
$$
\boxed{\phi(u(T))+\int_0^T\|u'(t)\|^2dt\le\phi(x).}
$$
这首先是精确的耗散不等式；若要建立能量的绝对连续性及真实耗散等号，可进一步证明凸函数沿绝对连续轨道的链式法则；即便得到该等号也不必有处处可微性，此处不需要该附加结论。

例如 $A$ 为 $\mathbb R^d$ 上的单值对称正半定矩阵 $B$，$J_h=(I+hB)^{-1}$，连续流为 $e^{-tB}x$。对任一特征值 $\beta\ge0$，指数公式化归为 $(1+t\beta/n)^{-n}\to e^{-t\beta}$。上述一般性论证无须使用线性谱分解，因而也适用于前述非光滑多值关系以及变化的凸能量。

## 习题

<div data-mb-exercise="ch148-ex01">

证明隐式 Euler 步的离散速度不增，以及分段线性插值与实际图插值之间的误差界。

</div>
<div data-mb-exercise="ch148-ex02">

利用单调性证明隐式时间离散误差 $2M\sqrt{ht}$ 及指数公式，并推广至定义域闭包内的初值。

</div>
<div data-mb-exercise="ch148-ex03">

证明强预解收敛蕴涵相应收缩半群在有界闭时间区间上的一致收敛，说明利用图点恢复构造辅助初值的作用。

</div>
<div data-mb-exercise="ch148-ex04">

对凸次微分证明离散 EVI 与连续 EVI，并由离散耗散推出连续能量耗散不等式。

</div>
<div data-mb-exercise="ch148-ex05">

对 $A=\partial|x|$ 及有限维对称正半定矩阵的线性关系，分别计算隐式迭代及其指数公式，比较一般误差上界。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十八章)
