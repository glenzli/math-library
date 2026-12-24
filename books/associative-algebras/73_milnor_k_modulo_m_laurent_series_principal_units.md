# 第七十三章　Laurent 级数域的模整数 Milnor K 环：主单位为何消失

有理函数域的高阶温和剩余来自所有有限不可约位置。对单一位置的完备化，例如 Laurent 级数域，角分量和赋值之外还存在无限多个主单位系数。哪些系数在 Milnor K 群中真正产生独立信息？本章证明，当取模整数与剩余特征互素时，所有主单位都能在原域内开指定次数的根，因而模整数的 Milnor K 环完全由系数域和一个均匀化方向组成。证明不需要假定模整数操作保持任意正合列，也不需要借用范数剩余同构定理。

## 73.1 主单位的逐阶开根

设 $k$ 为域，$F=k((t))$ 为形式 Laurent 级数域，$m\ge2$ 是整数且 $m\cdot1_k\ne0$。记 $U=1+tk[[t]]$。任意 $f\in F^\times$ 唯一分解为
$$
 f=a t^r u,\qquad a\in k^\times,\quad r\in\mathbb Z,\quad u\in U,
 \tag{73.1}
$$
其中 $a$ 是最低非零次项的系数。对给定 $u=1+\sum_{j\ge1}u_jt^j$，寻找 $v=1+\sum_{j\ge1}v_jt^j$ 使 $v^m=u$。比较次数 $j$，在 $m$ 个因子中，若选中了任意一个 $v_jt^j$，其他因子就必须取常数项；不出现 $v_j$ 的贡献只依赖 $v_1,\ldots,v_{j-1}$。因此存在整数系数多项式 $P_j$ 使
$$
 [t^j]v^m=m v_j+P_j(v_1,\ldots,v_{j-1}).
$$
因 $m$ 在 $k$ 内可逆，递归式
$$
 v_j=\frac{u_j-P_j(v_1,\ldots,v_{j-1})}{m}
 \tag{73.2}
$$
唯一确定所有系数。形式幂级数相等按系数定义，所以无限递归确实产生 $v^m=u$，无须另加解析收敛条件。这也证明了 $U$ 上的乘方群同态 $u\mapsto u^m$ 是同构。

例如在 $k=\mathbb Q$、$m=2$ 时，若 $u=1+2t+3t^2+4t^3+\cdots$，前三次递推给 $v_1=1,v_2=1,v_3=1$。而在特征 $p$ 的域中，若 $m=p$，则
$$
 \left(1+\sum_{j\ge1}v_jt^j\right)^p
 =1+\sum_{j\ge1}v_j^p t^{pj}.
$$
所以 $1+t$ 不是任何主单位的 $p$ 次幂。这说明互素条件确有作用。

## 73.2 由主单位生成的理想

沿用第七十一章的记号，令 $R=K_*^M(k)$、$\lambda=\{-1\}\in R_1$。构造
$$
 T=R[\epsilon;\sigma]/(\epsilon^2-\lambda\epsilon),
 \qquad \sigma(r)=(-1)^j r\quad(r\in R_j),
 \tag{73.3}
$$
其中 $\epsilon$ 为次数一，$T_n=R_n\oplus R_{n-1}\epsilon$。第七十一章已验证从 $F$ 的 Milnor K 环出发的映射
$$
 \Phi_t(\{f\})=\{a\}+r\epsilon
 \tag{73.4}
$$
尊重全部 Steinberg 关系，这里 $f$ 按 (73.1) 分解。

反过来，系数域的嵌入给出 $R\to K_*^M(F)$，另取 $\epsilon\mapsto\{t\}$。分次交换性以及 $\{t,t\}=\{t,-1\}=\{-1,t\}$ 保证它诱导环同态 $i:T\to K_*^M(F)$。两个同态的复合在系数域生成元和 $\epsilon$ 上是恒等，因此 $\Phi_t i=\operatorname{id}_T$。

令 $I$ 为由所有次数一主单位符号 $\{u\}$（$u\in U$）生成的双边分次理想。显然 $I\subseteq\ker\Phi_t$。另一方面，按照 (73.1)，在商环 $K_*^M(F)/I$ 中有
$$
 [\{f\}]=[\{a\}]+r[\{t\}],
$$
所以 $i$ 复合商映射是满射。$\Phi_t$ 又诱导它的左逆，因而二者在该商上互逆。由此得到
$$
 \ker\Phi_t=I,\qquad K_*^M(F)=i(T)\oplus I
 \tag{73.5}
$$
作为分次阿贝尔群的直和；这并不意味着两个环的直积，因为 $i(T)$ 会乘到 $I$ 中。到这里尚未使用 $m$ 的条件。

## 73.3 模整数的完整分解

定义 $K_*^M(F)/m$ 为按每个次数取群商，乘法随分次环下降。由 (73.2)，每个 $\{u\}$ 都等于 $m\{v\}$，其中 $v\in U$。于是对 $I$ 中任意有限和
$$
 \xi=\sum_j\alpha_j\{u_j\}\beta_j
$$
逐项开根 $u_j=v_j^m$，即 $\xi=m\sum_j\alpha_j\{v_j\}\beta_j$，乘 $m$ 前的和仍在 $I$ 内。故 $I=mI$。直和 (73.5) 随即给出以下结论。

**定理。** 设 $k$ 为域，$m\ge2$ 且 $m\cdot1_k\ne0$。记 $\bar R=K_*^M(k)/m$、$\bar\lambda=\{-1\}\bmod m$。则
$$
 \boxed{K_*^M(k((t)))/m
 \cong\bar R[\epsilon;\sigma]/(\epsilon^2-\bar\lambda\epsilon).}
 \tag{73.6}
$$
特别地，在每个次数 $n\ge1$ 中，
$$
 K_n^M(k((t)))/m\cong
 (K_n^M(k)/m)\oplus(K_{n-1}^M(k)/m)\epsilon.
 \tag{73.7}
$$
两个坐标分别是角分量专门化和温和剩余；逆映射把 $a+b\epsilon$ 送为常数域嵌入下的 $a+b\{t\}$。

证明已经给出分解的每一步。注意模 $m$ 后单射性的依据是分裂，即 $\Phi_t i=\operatorname{id}$。若只有一个未分裂的整数群正合列，就不能径直假定取模整数仍保持左端单射。

若 $m$ 为奇数，因 $2\lambda=0$，在模 $m$ 群上 $2$ 可逆，故 $\bar\lambda=0$，均匀化方向的平方为零。若 $m$ 为偶数，平方是否为零还取决于 $-1$ 在 $k^\times/(k^\times)^m$ 中的类，不能统一删掉全部次数一元素的平方。

## 73.4 符号的显式两坐标运算

令 $a\in\bar R_n,b\in\bar R_{n-1},c\in\bar R_j,d\in\bar R_{j-1}$ 为齐次元素。按右置 $\epsilon$ 的约定，
$$
 (a+b\epsilon)(c+d\epsilon)
 =ac+\left(ad+(-1)^jbc+(-1)^{j-1}bd\bar\lambda\right)\epsilon.
 \tag{73.8}
$$
这是将 $\epsilon$ 移过 $c,d$，再将 $\epsilon^2$ 替换成 $\bar\lambda\epsilon$ 的结果。这里若 $j=0$，约定 $d=0$；若 $n=0$ 则 $b=0$。

例如 $f=a t^r u$、$g=b t^s v$，在次数二中有
$$
 \{f,g\}=\{a,b\}+
 \left(s\{a\}-r\{b\}+rs\bar\lambda\right)\epsilon
 \quad\bmod m.
 \tag{73.9}
$$
两个次数三的例子为
$$
 \{a,t,b\}=-\{a,b\}\epsilon,\qquad
 \{t,t,t\}=\bar\lambda^2\epsilon .
$$
主单位虽然无贡献，但交换符号和 $-1$ 坐标一般仍须保留。

## 73.5 改选均匀化元时的坐标变化

设 $t'=ctu$，$c\in k^\times,u\in U$。它也是赋值一的均匀化元。由符号等式，模 $m$ 后 $\{t'\}=\{t\}+\{c\}$。以 $\epsilon'=\{t'\}$ 代替 $\epsilon$，此前形式 $a+b\epsilon$ 变成
$$
 (a-b\{c\})+b\epsilon'.
 \tag{73.10}
$$
因此温和剩余 $b$ 不变，而专门化坐标变化。推导并不需要先证明全部级数的变量替换定理：$t'$ 自身的角分量及赋值足以识别其映射，且 $(1,\{t'\})$ 通过可逆的坐标变化给出了同样的二项分解。第七十一章的边界自身也已经证明与均匀化元的选择无关。

## 习题

<div data-mb-exercise="ch73-ex01">

在特征不为二的域上写出 $(1+at+bt^2+ct^3+O(t^4))^{1/2}$ 的前三个非恒定系数。解释在特征二如何找到失败的主单位。

</div>

<div data-mb-exercise="ch73-ex02">

不假定 $m$ 可逆，证明 $K_n^M(k((t)))\cong K_n^M(k)\oplus K_{n-1}^M(k)\epsilon\oplus I_n$，并解释模 $m$ 后第三个坐标未必消失。给出特征 $p$ 模 $p$ 的次数一具体非零例子。

</div>

<div data-mb-exercise="ch73-ex03">

取 $k=\mathbb Q$、$m=5$。设 $f=2t^{-3}(1+2t),g=3t^2(1+t^3)$，求 $\{f,g\}\bmod5$ 在 (73.7) 中的常数坐标和温和剩余坐标。

</div>

<div data-mb-exercise="ch73-ex04">

对任意满足定理条件的 $k,m$，计算 $\{t,a,t,b\}$ 与 $\{t,t,t,t\}$ 的分解，其中 $a,b\in k^\times$。当 $m$ 为奇数时两者如何变化？

</div>

<div data-mb-exercise="ch73-ex05">

设 $t'=ct(1+t)$、$c\in k^\times$。证明在次数二中，原坐标 $(\alpha,\beta)$ 在 $t'$ 下变为 $(\alpha-\beta\{c\},\beta)$。再直接利用角分量与两参数剩余公式验证这一结果对 $\{at^r,bt^s\}$ 成立。

</div>
