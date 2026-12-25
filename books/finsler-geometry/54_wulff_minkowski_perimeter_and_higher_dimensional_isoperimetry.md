# 第五十四章　在 Minkowski 空间中，为什么按自己的范数球向外加厚可以得到高维尖锐等周不等式

第三十四、三十五章用平面支撑函数和混合面积研究了各向异性周长。现在要在任意维的平移不变 Finsler 模型中建立同类不等式，并把它与梯度能量使用的余切范数准确匹配。关键是沿切向单位球作 Minkowski 加厚，在每个边界点得到的第一阶厚度不是固定一，而是该球在边界法向的支撑函数；由 Brunn–Minkowski 不等式即可从体积增长推出尖锐的各向异性周长下界。

## 54.1 Wulff 单位球与边界能量

沿用第五十二、五十三章的模型，$F$ 为 $\mathbb R^n$ 上可逆、光滑强凸 Minkowski 范数，$n\ge2$。令 $W=\{x:F(x)\le1\}$ 为闭单位球，$\omega_F=|W|$ 是其 Lebesgue 体积，$H=F^*$。由对偶定义，$W$ 的支撑函数

$$
 h_W(a)=\sup_{x\in W}a\cdot x=H(a).
$$

对具有紧致 $C^2$ 边界的有界域 $E$，在 Euclidean 外单位法向 $\nu_E$ 下定义各向异性周长

$$
 P_H(E)=\int_{\partial E}H(\nu_E)\,dS.
 \tag{54.1}
$$

这个量并非沿边界简单积分某个切向长度，而是以单位球的法向支撑厚度加权 Euclidean 面积元。对偶关系将它与函数的余切梯度范数 $H(du)$ 联系起来。我们固定 Lebesgue 测度和通常面积元；如果改用 BH 或 HT 的常密度规范，必须同时按适当方式重写体积和周长的数值。

## 54.2 Minkowski 加厚的一阶公式

定义 Minkowski 加厚 $E+tW=\{x+ty:x\in E,y\in W\}$，$t\ge0$。为避免边界开闭的区别，以下可用闭域 $\overline E$ 计算体积，其边界零测。

**命题 54.1。** 若 $E$ 有界且具有紧致嵌入的 $C^2$ 边界，则

$$
 \boxed{|\,\overline E+tW\,|
      =|E|+tP_H(E)+O(t^2),\qquad t\downarrow0.}
 \tag{54.2}
$$

**证明。** 取边界上的正常管状邻域，令 $\delta$ 为有符号 Euclidean 距离（域内为负、域外为正）。充分小的管宽上一切最近点唯一，可将外侧点写成 $x=y+s\nu_E(y)$，$s=\delta(x)\ge0$；此处 $\nabla\delta(x)=\nu_E(y)$，且二阶导数有统一界。记 $R=\max_{w\in W}|w|$。加厚后的新外点有 $0\le s\le Rt$，因为 $W$ 紧且所有位移长度至多 $Rt$。

若 $x\in\overline E+tW$，取 $w\in W$ 使 $z=x-tw\in\overline E$。则

$$
 0\ge\delta(z)=s-t\nu_E(y)\cdot w+O(t^2),
$$

故 $s\le tH(\nu_E(y))+Ct^2$。反过来，若 $s\le tH(\nu_E(y))-Ct^2$，取实现支撑最大值的 $w\in W$。只要 $C$ 选得不小于 Taylor 余项的统一界，就有 $\delta(x-tw)\le0$，因此 $x\in\overline E+tW$。

这样加厚新增区域被两个法向管状层夹住，其高度为 $tH(\nu_E(y))\pm Ct^2$（小 $t$ 时下界亦非负，因为 $H$ 在单位球面有正下界）。管状坐标的体积 Jacobian 为 $1+O(s)$，统一成立。这两层的体积都等于 $t\int_{\partial E}H(\nu_E)\,dS+O(t^2)$，由夹逼得 (54.2)。证毕。

该证明没有假设 $E$ 凸；所需的是小法管中的距离光滑性及一致余项。这也是为何 (54.2) 适合应用到一般光滑函数的正则水平集，而不只凸水平集。

## 54.3 Brunn–Minkowski 与尖锐周长界

使用标准外部输入 Brunn–Minkowski 不等式：对非空紧集 $A,B\subset\mathbb R^n$（本章使用具有有限正 Lebesgue 测度的情形），有

$$
 |A+B|^{1/n}\ge|A|^{1/n}+|B|^{1/n}.
 \tag{54.3}
$$

对于具有内点的凸体，取等当且仅当它们互为平移与正比例缩放所得。本章将一般不等式及凸体等号条件作为经典凸几何定理，不在此重证。

**定理 54.2（Wulff 等周不等式）。** 对上述光滑有界域 $E$，

$$
 \boxed{P_H(E)\ge n\omega_F^{1/n}|E|^{(n-1)/n}.}
 \tag{54.4}
$$

在单位球缩放和平移的域上取等。

**证明。** 由 (54.3) 应用于 $\overline E$ 与 $tW$，

$$
 |\,\overline E+tW\,|^{1/n}\ge |E|^{1/n}+t\omega_F^{1/n}.
$$

在 $t=0$ 右导数比较，再用 (54.2)，得到
$P_H(E)/(n|E|^{(n-1)/n})\ge\omega_F^{1/n}$。对 $E=b+\rho W$，$\rho>0$，有 $\overline E+tW=b+(\rho+t)W$（利用凸性），因此周长等于体积的右导数 $n\omega_F\rho^{n-1}$，恰满足球形等号。证毕。

这个最优形状称 Wulff 形状；在一般 Minkowski 范数下，它不需是 Euclidean 圆球。若把 $H$ 错换为 $F$，则支撑球也会随之改成极球，不能将两种等周常数混用。

## 54.4 凸体情形的等号唯一性

对有 $C^2$ 边界的凸体 $E$，还可借 (54.3) 的凸体等号条件证明必要性。令

$$
 g(t)=|E+tW|^{1/n},\qquad t\ge0.
$$

由 Minkowski 运算对凸体的仿射相容性，

$$
 (1-\lambda)(E+t_1W)+\lambda(E+t_2W)
 =E+((1-\lambda)t_1+\lambda t_2)W ,
$$

结合 (54.3) 得 $g$ 凹。若 (54.4) 取等，则 $g'_+(0)=\omega_F^{1/n}$。凹函数位于其初始右导数切线下方，所以 $g(t)\le g(0)+t\omega_F^{1/n}$；而 Brunn–Minkowski 刚好给相反下界。因此所有 $t>0$ 均有

$$
 g(t)=g(0)+t\omega_F^{1/n}.
$$

应用凸体 Brunn–Minkowski 的等号条件（任取一个 $t>0$）得 $E$ 必为 $W$ 的平移后的正比例缩放体。这里的完整唯一性结论只对凸体证明；任意有限周长集合的 Wulff 等号分类需要进一步几何测度论。

## 54.5 椭球变换验证与常数尺度

令 $F(x)=\sqrt{x^TGx}$，$G$ 实对称正定。此时 $W=G^{-1/2}B_2^n$，若 $\omega_n$ 为 Euclidean 单位球体积，

$$
 \omega_F=\omega_n/\sqrt{\det G},\qquad
 H(\nu)=\sqrt{\nu^TG^{-1}\nu}.
$$

取线性变换 $C=G^{1/2}$。边界面积变换为 $dS_{CE}=|\det C|\,|C^{-T}\nu_E|\,dS_E$，来自切超平面体积 Jacobian 或余因子公式。故

$$
 P_H(E)=(\det G)^{-1/2}P_{\rm Eucl}(CE),\qquad
 |CE|=\sqrt{\det G}|E|.
$$

Euclidean 等周不等式变换回去正好给出 (54.4) 的因子 $n(\omega_n/\sqrt{\det G})^{1/n}$，吻合 Minkowski 加厚推导。一般非椭球 $W$ 则不能仅通过线性坐标变换化为 Euclidean 模型，而上述加厚证明仍有效。

下一章将使用 (54.4) 比较函数各个超水平集的各向异性周长，建立 Wulff 径向重排及其对应的尖锐 Sobolev 常数。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 取 $n=3,E=2W$，求 $\operatorname{vol}(E+tW)$ 的三次多项式、$P_H(E)$，并核对 (54.4) 的等号。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 对 $n=2,G=\operatorname{diag}(4,9)$ 的椭球范数，求 $\omega_F$ 与 (54.4) 的尖锐常数 $2\omega_F^{1/2}$。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 对任意有 $C^2$ 边界的域 $E$ 及固定 $a>0$，用面积元变换证明 $P_H(aE)=a^{n-1}P_H(E)$，并说明尺度律与 (54.4) 一致。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 在命题 54.1 中，用边界有符号距离直接解释为什么加厚高度的第一阶项是 $tH(\nu_E)$，而不应是 $tF(\nu_E)$。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 对凸体 $E$，若 (54.4) 取等，利用 $g(t)=|E+tW|^{1/n}$ 的凹性和 Brunn–Minkowski 下界证明 $g(t)$ 必为仿射函数，并据等号条件说明其形状。

</div>

[查看本章题解](SOLUTIONS.md#第五十四章)
