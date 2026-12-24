# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

由例 1.2 与定义 1.3，$\|x\|^2=|1+i|^2+|2|^2=2+4=6$，所以 $v=(1+i,2)/\sqrt6$。两个 $h_\pm$ 都有长度平方 $(1+1)/2=1$，且
$$
\langle h_+,h_-\rangle=\frac{1+(-i)(-i)}2=0.
$$
另一个次序由共轭对称性也得到零。因此由命题 1.6，$\mathcal H$ 是标准正交基。

在 $\mathcal E$ 中，对 $v$ 的两个坐标取模平方，按定义 1.8 得到概率对 $(2/6,4/6)=(1/3,2/3)$。在 $\mathcal H$ 中，要对放在第一变量的基向量取共轭：
$$
\langle h_+,v\rangle=\frac{1+i-2i}{\sqrt{12}}=\frac{1-i}{\sqrt{12}},
\qquad
\langle h_-,v\rangle=\frac{1+i+2i}{\sqrt{12}}=\frac{1+3i}{\sqrt{12}}.
$$
取模平方，依次得到 $2/12$ 和 $10/12$，所以概率对是 $(1/6,5/6)$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

因为 $|e^{i\theta}|=1$，所以 $v_\theta$ 的长度平方为 $1$。在 $\mathcal E$ 中，按定义 1.8 得到 $(1/2,1/2)$，与 $\theta$ 无关。在 $\mathcal F$ 中，沿用例题 1.10 的坐标公式，两项坐标是 $(1+e^{i\theta})/2$ 与 $(1-e^{i\theta})/2$。由于
$$
|1\pm e^{i\theta}|^2=(1\pm e^{i\theta})(1\pm e^{-i\theta})
=2\pm 2\cos\theta,
$$
概率对为 $\bigl((1+\cos\theta)/2,(1-\cos\theta)/2\bigr)$。

两组基中的对应概率都相同，当且仅当 $\cos\theta=\cos\phi$。利用
$$
\cos\theta-\cos\phi
=-2\sin\!\left(\frac{\theta+\phi}{2}\right)
   \sin\!\left(\frac{\theta-\phi}{2}\right),
$$
这个条件等价于 $\theta-\phi\in 2\pi\mathbb Z$ 或 $\theta+\phi\in 2\pi\mathbb Z$。

例如取 $\theta=\pi/2$、$\phi=-\pi/2$。两个向量的第一坐标同为 $1/\sqrt2$，若它们按定义 1.4 相位等价，共同因子就必须是 $1$。而它们的第二坐标分别是 $i/\sqrt2$ 与 $-i/\sqrt2$，并不相等，所以这两个向量不全局相位等价。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

令 $\ell_j=\|g_j\|$。基向量非零，故每个 $\ell_j>0$。令 $e_j=g_j/\ell_j$。按定义 1.3，$e_j$ 是单位向量；按定义 1.1，缩放只把 $\langle g_j,g_k\rangle$ 乘以 $1/(\ell_j\ell_k)$，所以不同向量仍然正交。这 $n$ 个向量由命题 1.6 构成标准正交基。

将原展开改写为 $v=\sum_{j=1}^n b_j\ell_j e_j$。由命题 1.6 和定义 1.8，归一化后的基给出的标签 $j$ 的概率为
$$
|\langle e_j,v\rangle|^2=|b_j\ell_j|^2=|b_j|^2\|g_j\|^2.
$$

若每个 $g_j$ 都是单位向量，则原基本来就是标准正交基，命题 1.6 保证所问的模平方和对每个单位向量都为 $1$。反过来，假设该和对每个单位向量都为 $1$。固定任意 $k$，代入单位向量 $v=e_k$。由于正交，$\langle g_j,e_k\rangle=0$ 对 $j\ne k$ 成立，而 $\langle g_k,e_k\rangle=\langle \ell_k e_k,e_k\rangle=\ell_k$，因为 $\ell_k$ 是正实数。此时模平方和就是 $\ell_k^2$，所以 $\ell_k=1$。$k$ 是任意的，故每个 $g_j$ 都是单位向量。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

先找一个与 $v$ 正交的单位向量。取 $u=(-\bar b,\bar a)$。由例 1.2，
$$
\langle v,u\rangle=-\bar a\bar b+\bar b\bar a=0,
\qquad
\|u\|^2=|b|^2+|a|^2=1.
$$
现在令
$$
m_1=\sqrt t\,v+\sqrt{1-t}\,u,\qquad
m_2=\sqrt{1-t}\,v-\sqrt t\,u.
$$
由定义 1.1，展开内积时涉及 $\langle v,u\rangle$ 或 $\langle u,v\rangle$ 的项都为零。两个长度平方都是 $t+(1-t)=1$，且
$$
\langle m_1,m_2\rangle=\sqrt t\,\sqrt{1-t}-\sqrt{1-t}\,\sqrt t=0.
$$
故由命题 1.6，$(m_1,m_2)$ 是标准正交基。又因各系数为实数，$\langle m_1,v\rangle=\sqrt t$，$\langle m_2,v\rangle=\sqrt{1-t}$。由定义 1.8，概率依次为 $t$ 和 $1-t$。

整个构造没有除以 $\sqrt t$ 或 $\sqrt{1-t}$。当 $t=0$ 时，所得基是 $(u,v)$；当 $t=1$ 时，所得基是 $(v,-u)$。两个端点都符合要求。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

**证明。** 若 $v\sim w$，则命题 1.9 对任意有序标准正交基都适用，因此每个标签的概率相同。

反过来，设两者在每组有序标准正交基中的概率都相同。因为 $v$ 是单位向量，可用命题 1.7 将它补成一组以 $e_1=v$ 开头的标准正交基 $(e_1,\ldots,e_n)$。在这组基中，$v$ 给标签 $1$ 的概率是 $|\langle v,v\rangle|^2=1$，所以 $w$ 给这个标签的概率也为 $1$。因此
$$
|\langle v,w\rangle|^2=1.
$$
由命题 1.6 和 $\|w\|=1$，其余坐标的模平方和为零。每项非负，故 $\langle e_j,w\rangle=0$ 对所有 $2\le j\le n$ 成立；若 $n=1$，原本就没有其余坐标。再用命题 1.6 的展开式，得到 $w=\langle v,w\rangle v$。这个因子的模是 $1$，故由定义 1.4，$v\sim w$。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解。** 在标准内积下，$M^*=\begin{pmatrix}0&1\\4&0\end{pmatrix}\ne M$，所以 $M$ 不自伴。令 $G=\begin{pmatrix}1&0\\0&4\end{pmatrix}$，则 $\langle x,y\rangle_G=x^*Gy$。该式对第二个位置线性，满足共轭对称性，且 $\langle x,x\rangle_G=|x_1|^2+4|x_2|^2$ 只在 $x=0$ 时为零，确实是 Hermite 内积。计算得
$$
M^*G=\begin{pmatrix}0&4\\4&0\end{pmatrix}=GM.
$$
因此对所有 $x,y\in\mathbb C^2$，
$$
\langle Mx,y\rangle_G=x^*M^*Gy=x^*GMy=\langle x,My\rangle_G.
$$
按定义 2.2，$M$ 对这个内积自伴。

特征多项式是 $t^2-4$。对特征值 $\pm2$，可分别取向量 $v_\pm=(2,\pm1)^{\mathsf T}$，因为 $Mv_\pm=(\pm4,2)^{\mathsf T}=(\pm2)v_\pm$。它们各自的范数平方是 $4+4=8$，而 $\langle v_+,v_-\rangle_G=4-4=0$。故 $v_+/\sqrt8$ 与 $v_-/\sqrt8$ 是所求的正交归一基。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解。** 特征多项式是 $(t-1)(t-2)$。解 $(B-I)x=0$ 得 $x_2=0$；解 $(B-2I)x=0$ 得 $x_1=x_2$。故
$$
E_1=\mathbb C\begin{pmatrix}1\\0\end{pmatrix},
\qquad
E_2=\mathbb C\begin{pmatrix}1\\1\end{pmatrix}.
$$
一组特征向量基必须从这两条直线各取一个非零向量。但 $(a,0)^{\mathsf T}$ 和 $(b,b)^{\mathsf T}$ 的内积是 $\bar a b$，在 $a,b$ 都非零时不为零。因此不存在正交归一的特征向量基。

$E_1^\perp$ 由 $(0,1)^{\mathsf T}$ 张成，而 $B(0,1)^{\mathsf T}=(1,2)^{\mathsf T}$ 不在其中。定理 2.8 的归纳在这里无法照搬：若取 $e=(1,0)^{\mathsf T}$、$w=(0,1)^{\mathsf T}$，则 $\langle e,Bw\rangle=1$，而 $\langle Be,w\rangle=0$，两者不能用自伴等式互换。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解。** $A^*=A$，且 $\|\psi\|^2=(1+1)/2=1$。令
$$
u=\frac1{\sqrt2}(1,1,0)^{\mathsf T},\qquad
v=\frac1{\sqrt2}(1,-1,0)^{\mathsf T},\qquad
w=(0,0,1)^{\mathsf T}.
$$
三者范数均为 $1$，且两两内积为零。矩阵相乘给出 $Au=3u$、$Av=v$、$Aw=w$。由于它们组成一组基，按命题 2.9 的分组，读数为 $3$ 和 $1$，对应的特征空间分别为 $\mathbb Cu$ 和 $\operatorname{span}\{v,w\}$。

沿 $u$ 的系数是 $\langle u,\psi\rangle=1/2$，于是
$$
P_3\psi=\frac1{2\sqrt2}\begin{pmatrix}1\\1\\0\end{pmatrix},
\qquad
P_1\psi=\psi-P_3\psi=\frac1{2\sqrt2}\begin{pmatrix}1\\-1\\2i\end{pmatrix}.
$$
两者的范数平方分别为 $1/4$ 和 $3/4$。故读到 $3$ 的概率是 $1/4$，读到 $1$ 的概率是 $3/4$，期望为 $3\cdot(1/4)+1\cdot(3/4)=3/2$。

由命题 2.9，$P_1\psi$ 是 $E_1$ 中唯一使 $\psi-P_1\psi$ 与 $E_1$ 正交的向量。改选 $E_1$ 的正交归一基，只会改变这个投影的坐标，不会改变投影向量或它的范数平方。因此读到 $1$ 的概率不变。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解。** 设 $\psi$ 是单位状态。由定义 2.10 及概率之和为 $1$，
$$
\mathbb E_\psi[A]-a
=\sum_{\lambda\in\Lambda}(\lambda-a)\|P_\lambda\psi\|^2.
$$
每项非负，所以期望等于 $a$ 当且仅当对每个 $\lambda>a$ 都有 $P_\lambda\psi=0$。由命题 2.9 的正交直和分解，这又等价于 $\psi\in E_a$。同样，
$$
b-\mathbb E_\psi[A]
=\sum_{\lambda\in\Lambda}(b-\lambda)\|P_\lambda\psi\|^2.
$$
右边等于零当且仅当所有 $\lambda<b$ 的分量都为零，即 $\psi\in E_b$。

若 $a=b$，由命题 2.9，整个空间就是 $E_a$，任一单位状态的期望都等于 $a$。若 $a<b$，取单位向量 $u\in E_a$、$v\in E_b$；由命题 2.5，$u\perp v$。对给定的 $m\in[a,b]$，取
$$
\psi=\sqrt{\frac{b-m}{b-a}}\,u+\sqrt{\frac{m-a}{b-a}}\,v.
$$
两个系数的平方之和为 $1$，所以 $\psi$ 是单位向量。它在 $E_a,E_b$ 上的投影就是所写的两个分量，在其余特征空间上的投影为零。因此期望为
$$
a\frac{b-m}{b-a}+b\frac{m-a}{b-a}=m.
$$

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解。** 令 $H=(C-C^*)/(2i)$。取共轭转置得到 $H^*=(C^*-C)/(-2i)=H$，故 $H$ 在标准内积下自伴。任取单位向量 $\psi$，记 $z=\langle\psi,C\psi\rangle$。由标准内积的表达式，
$$
\langle\psi,C^*\psi\rangle
=\langle C\psi,\psi\rangle
=\overline z.
$$
于是 $\langle\psi,H\psi\rangle=(z-\overline z)/(2i)=0$，最后一步用了题设中的实数条件。

由定理 2.8，$H$ 有一组正交归一的特征向量基。若其中一个单位向量 $u$ 满足 $Hu=\eta u$，则 $0=\langle u,Hu\rangle=\eta$。因此 $H$ 在这组基的每个向量上都取零，线性性给出 $H=0$，即 $C=C^*$。

只检验实坐标的单位向量则不够。例如在二维中取
$$
C=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
对任意实坐标向量 $x=(a,b)^{\mathsf T}$，有 $\langle x,Cx\rangle=ab-ba=0$，但 $C^*=-C\ne C$。对复单位向量 $(1,i)^{\mathsf T}/\sqrt2$，该内积反而等于 $i$。这个反例可以在其余坐标补上零块，适用于所有 $n\ge2$。当 $n=1$ 时，检验实单位向量 $1$ 已经能判定矩阵的唯一条目是否为实数。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 令 $u_+=(e_2+e_3)/\sqrt 2$，$u_-=(e_2-e_3)/\sqrt 2$，其中 $e_1,e_2,e_3$ 为标准基向量。由坐标内积可知，$e_1,u_+,u_-$ 构成正交归一基。直接相乘给出 $He_1=2e_1$、$Hu_+=2u_+$、$Hu_-=0$。因此特征值 $0$ 的子空间投影为

$$
P_0=u_-u_-^*=\frac12
\begin{pmatrix}
0&0&0\\
0&1&-1\\
0&-1&1
\end{pmatrix}.
$$

特征值 $2$ 的子空间是它的正交补，故 $P_2=I-P_0$。记 $\eta=e^{-2it}$。由定义 3.1，

$$
U_H(t)=P_0+\eta P_2
=\begin{pmatrix}
\eta&0&0\\
0&(1+\eta)/2&(\eta-1)/2\\
0&(\eta-1)/2&(1+\eta)/2
\end{pmatrix}.
$$

若 $U_H(t)=I$，把等式作用在 $e_1$ 上，得到 $\eta=1$。反过来，若 $\eta=1$，则 $U_H(t)=P_0+P_2=I$。所以全部解为 $t\in\pi\mathbb Z$。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 因为 $c$ 为实数，$H+cI$ 仍然自伴。对 $H$ 的每个特征值 $\lambda$，有

$$
\ker\bigl((H+cI)-(\lambda+c)I\bigr)=\ker(H-\lambda I).
$$

这些子空间已经正交直和为整个空间，且不同的 $\lambda$ 平移后仍不同。所以 $H+cI$ 的谱分解使用相同的投影 $P_\lambda$，只是相应的特征值改为 $\lambda+c$。由定义 3.1，

$$
U_{H+cI}(t)=\sum_\lambda e^{-it(\lambda+c)}P_\lambda
=e^{-itc}U_H(t).
$$

设单位初态为 $\psi_0$，测量基为 $b_1,\ldots,b_n$。由命题 3.3，两条演化后的状态都是单位向量，故可以使用第一章的基测量规则。对应 $b_j$ 的振幅只相差因子 $e^{-itc}$，而这个因子的模为一，所以每个结果的概率都相同。

状态向量恰好相等的条件则是 $e^{-itc}=1$，因为 $U_H(t)\psi_0$ 的范数为一，不是零向量。也就是 $ct\in 2\pi\mathbb Z$。若 $c=0$，所有时刻都相等；若 $c\ne 0$，这些时刻恰为 $t=2\pi k/c$，其中 $k\in\mathbb Z$。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 令 $\omega=\sqrt{\Delta^2+g^2}$。直接计算得到 $H^2=\omega^2 I$。若 $\omega=0$，则 $\Delta=g=0$，所以 $H=0$。由定义 3.1，状态一直是 $e_1$，第二个结果的概率一直为零。

现在设 $\omega>0$。对 $H$ 的任一特征值 $\lambda$，把 $H^2=\omega^2 I$ 作用在对应的非零特征向量上，得到 $\lambda^2=\omega^2$。于是

$$
e^{-it\lambda}=\cos(\omega t)-i\frac{\lambda}{\omega}\sin(\omega t).
$$

代入定义 3.1，再用第二章谱分解的 $\sum_\lambda P_\lambda=I$ 和 $\sum_\lambda\lambda P_\lambda=H$，有

$$
U_H(t)=\cos(\omega t)I-i\frac{\sin(\omega t)}{\omega}H.
$$

由于 $He_1=(\Delta,g)^{\mathsf T}$，演化后状态的第二个坐标是 $-ig\sin(\omega t)/\omega$。命题 3.3 保证状态仍是单位向量，所以按第一章的测量规则，

$$
p_2(t)=\frac{g^2}{\omega^2}\sin^2(\omega t).
$$

等式右边的两个因子都在 $[0,1]$ 内。要使乘积为 $1$，必须且只须两个因子都等于 $1$。第一个条件等价于 $\Delta=0$ 且 $g\ne 0$；在这个条件下，$\omega=|g|$，第二个条件给出全部时刻

$$
t=\frac{\pi/2+k\pi}{|g|},\qquad k\in\mathbb Z.
$$

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 先设 $HK=KH$。若 $Ky=\mu y$，则 $K(Hy)=H(Ky)=\mu Hy$，所以 $H$ 把 $K$ 的每个特征子空间映入它自身。由定义 3.1，$U_K(s)$ 在这个子空间上是数乘 $e^{-is\mu}$，因此 $H$ 与 $U_K(s)$ 在每个这样的子空间上可交换。由于 $K$ 是有限维自伴矩阵，第二章谱定理保证这些子空间张成整个空间，故 $HU_K(s)=U_K(s)H$。

若 $Hx=\lambda x$，上式给出 $H(U_K(s)x)=\lambda U_K(s)x$。这说明 $U_K(s)$ 也把 $H$ 的每个特征子空间映入自身。$U_H(t)$ 在这些子空间上分别是标量乘法，因此 $U_H(t)$ 与 $U_K(s)$ 在整个空间上可交换。

反过来，假定两条演化对所有 $s,t$ 都可交换。固定 $s$，把等式两边作用在任一固定向量上，再对 $t$ 在 $0$ 处求导。由命题 3.6，$U_H'(0)=-iH$，所以 $HU_K(s)=U_K(s)H$。这个等式对所有 $s$ 成立。再对 $s$ 在 $0$ 处求导，由 $U_K'(0)=-iK$ 得到 $HK=KH$。

对题给的一对矩阵，例题 3.8 给出 $U_H(\pi/4)=(I-iH)/\sqrt 2$。对角矩阵 $K$ 的特征值为 $1,-1$，对两条坐标轴应用定义 3.1，得到 $U_K(\pi/4)=(I-iK)/\sqrt 2$。相减可得

$$
U_H(\pi/4)U_K(\pi/4)-U_K(\pi/4)U_H(\pi/4)
=-\frac12(HK-KH).
$$

直接相乘得到 $HK=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 与 $KH=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$，因此上式不为零。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 记 $A=W'(0)$。由定义 3.5，$W$ 的各列在零时刻可微，导数是 $A$ 的相应各列。时间变量是实数，标量复共轭可以与差商的极限交换，所以 $W(t)^*$ 在零时刻的导数是 $A^*$。用坐标乘法法则对 $W(t)^*W(t)=I$ 在零时刻求导，结合 $W(0)=I$，得

$$
A^*+A=0.
$$

令 $H=iA$，则 $H^*=-iA^*=iA=H$。

接着固定任意 $t\in\mathbb R$ 和 $x\in\mathbb C^n$。由群律 $W(t+h)=W(h)W(t)$，有

$$
\frac{W(t+h)x-W(t)x}{h}
=\frac{W(h)-I}{h}\,W(t)x
\longrightarrow A W(t)x.
$$

这里应用零点的强可微性时，$W(t)x$ 是一个固定向量。因此 $t\mapsto W(t)x$ 在每个时刻都可微，且满足 $i(W(t)x)'=H W(t)x$，零时刻的值为 $x$。定理 3.7 的初值唯一性给出 $W(t)x=U_H(t)x$。因为这对所有 $x$ 成立，所以 $W(t)=U_H(t)$。

最后，若某个自伴矩阵生成同一族 $W(t)$，命题 3.6 要求其零时刻导数为 $-iH$，于是只能有 $H=iW'(0)$。这就证明了唯一性。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 由 4.1 节的制备公式，
$$
\rho_p=p e_1e_1^*+(1-p)Q_+
=\frac12\begin{pmatrix}1+p&1-p\\1-p&1-p\end{pmatrix}.
$$
它的迹为 $1$，行列式为 $p(1-p)/2$，故特征多项式是 $\lambda^2-\lambda+p(1-p)/2$。两个根为
$$
\lambda_\pm=\frac{1\pm\sqrt{1-2p(1-p)}}{2}.
$$
当 $p=0$ 或 $p=1$ 时，特征值为 $1,0$，由命题 4.4 知此时为纯态。当 $0<p<1$ 时，两个非负特征值的乘积为正，所以两者都为正，状态是混合态。这时，特征值的乘积是制备权重乘积的一半，因而两组数并不相同。

由命题 4.5 和引理 4.2，正号结果的概率是
$$
\operatorname{tr}(Q_+\rho_p)
=p|\psi_+^*e_1|^2+(1-p)|\psi_+^*\psi_+|^2
=1-\frac p2.
$$
负号结果的概率为 $p/2$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 由命题 4.4，$\rho$ 有一组正交归一特征向量，特征值 $\lambda_j\ge 0$ 且 $\sum_j\lambda_j=1$。$\rho^2$ 在同一组基中的特征值为 $\lambda_j^2$，故由引理 4.2 的换基公式，$\operatorname{tr}(\rho^2)=\sum_j\lambda_j^2$。

对于下界，
$$
0\le \sum_j\left(\lambda_j-\frac1d\right)^2
=\sum_j\lambda_j^2-\frac1d.
$$
等号成立当且仅当所有 $\lambda_j=1/d$，即 $\rho=I_d/d$。

对于上界，
$$
1=\left(\sum_j\lambda_j\right)^2
=\sum_j\lambda_j^2+2\sum_{j<k}\lambda_j\lambda_k
\ge \sum_j\lambda_j^2.
$$
等号成立当且仅当每一对不同指标的乘积均为零。由于特征值之和为 $1$，这等价于恰有一个正特征值，再由命题 4.4，等价于 $\rho$ 为纯态。两个等号同时成立要求 $1/d=1$，所以只在 $d=1$ 时发生，此时 $\rho=[1]$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 按不同特征值分组，三个谱投影是
$$
P_{-1}=e_1e_1^*,\qquad P_0=e_2e_2^*+e_3e_3^*,\qquad P_1=e_4e_4^*.
$$
对 $\psi$，三个投影分量的模平方依次为 $1/2,0,1/2$；对 $\varphi$，则为 $0,1,0$。依命题 4.5，$\rho_p$ 的读数分布和均值为
$$
\bigl(\Pr_{\rho_p}(-1),\Pr_{\rho_p}(0),\Pr_{\rho_p}(1)\bigr)
=\left(\frac p2,1-p,\frac p2\right),
\qquad
\mathbb E_{\rho_p}[A]=-\frac p2+\frac p2=0.
$$
所以完整分布能通过 $p=1-\Pr_{\rho_p}(0)$ 确定 $p$，均值却对所有 $p$ 都相同。

由于 $\psi,\varphi$ 正交，$\chi=\sqrt p\,\psi+\sqrt{1-p}\,\varphi$ 是单位向量。$P_{-1}$ 与 $P_1$ 都消去 $\varphi$，$P_0$ 消去 $\psi$，故对 $\chi$ 测量 $A$ 的分布仍为 $(p/2,1-p,p/2)$。要区分 $\chi\chi^*$ 和 $\rho_p$，可改用互补投影 $P=\chi\chi^*$ 和 $I_4-P$。纯态 $\chi\chi^*$ 得到第一个结果的概率是 $1$；对 $\rho_p$，该概率为
$$
p|\chi^*\psi|^2+(1-p)|\chi^*\varphi|^2
=p^2+(1-p)^2=1-2p(1-p)<1.
$$

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 由定义 4.3，自伴且迹为 $1$ 的候选矩阵可写成
$$
\rho=\begin{pmatrix}a&x-iy\\x+iy&1-a\end{pmatrix},
\qquad a,x,y\in\mathbb R.
$$
由命题 4.5 和引理 4.2，第一个结果的概率是 $v^*\rho v$。分别代入三个测量向量，得到
$$
e_1^*\rho e_1=a,\qquad
\psi_+^*\rho\psi_+=\frac12+x,\qquad
w^*\rho w=\frac12+y.
$$
所以若状态存在，其矩阵唯一，参数是 $a=\alpha$、$x=\beta-1/2$、$y=\gamma-1/2$。

这个矩阵已经自伴且迹为 $1$。因为两个实特征值的和为 $1$，它们都非负当且仅当其乘积即行列式非负：若乘积非负而有一个负特征值，另一个也须非正，这与和为 $1$ 矛盾。因此由命题 4.4，可实现的充要条件是
$$
\left(\beta-\frac12\right)^2+\left(\gamma-\frac12\right)^2
\le \alpha(1-\alpha).
$$
满足此条件时，上述矩阵给出的三项概率恰为指定数据。等号成立时，一个特征值为零，另一个为 $1$，故为纯态；严格不等时两个特征值都为正，故为混合态。例如，$(\alpha,\beta,\gamma)=(1/2,1,1)$ 的三项虽各在 $[0,1]$ 内，却不满足此条件。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 若 $\rho(t)$ 对所有 $t$ 都等于 $\rho_0$，则它在 $t=0$ 的导数为零。命题 4.9 给出
$$
0=-i(H\rho_0-\rho_0H),
$$
故 $H\rho_0=\rho_0H$。反过来，若 $H$ 与 $\rho_0$ 可交换，归纳可知每个 $H^n$ 都与 $\rho_0$ 可交换。对矩阵指数的收敛级数取和，$e^{-itH}$ 也与 $\rho_0$ 可交换，于是
$$
e^{-itH}\rho_0e^{itH}
=\rho_0e^{-itH}e^{itH}
=\rho_0.
$$

在给定的三维例子中，记 $h_1=h_2=0$、$h_3=1$。交换式左边之差的第 $(j,k)$ 个元为
$$
(H\rho_0-\rho_0H)_{jk}=(h_j-h_k)(\rho_0)_{jk}.
$$
因此连接前两个坐标与第三个坐标的矩阵元必须为零，而左上角的 $2\times2$ 块内不必为对角形。所有不随时间变化的密度算符恰为
$$
\rho_0=\begin{pmatrix}B&0\\0&c\end{pmatrix},
\qquad
B\in\mathbb C^{2\times 2},\quad B=B^*,\quad
x^*Bx\ge 0\ \ \text{对所有 }x\in\mathbb C^2,\quad
c\ge 0,\quad \operatorname{tr}B+c=1.
$$
这些正半定条件来自二次型 $x^*Bx+c|s|^2$：它对所有 $(x,s)\in\mathbb C^2\times\mathbb C$ 非负，当且仅当两块各自正半定。

例如，取 $u=(e_1+e_2)/\sqrt2$，则
$$
\rho_0=\tfrac12 uu^*+\tfrac12 e_3e_3^*
=\frac14\begin{pmatrix}1&1&0\\1&1&0\\0&0&2\end{pmatrix}.
$$
它具有所需的分块形式，但不是对角矩阵。由于 $u,e_3$ 正交，它有两个正特征值 $1/2,1/2$，由命题 4.4 知它是混合态。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** 在标准乘积基中，
$|ij\rangle\langle k\ell|=(|i\rangle\langle k|)_A\otimes(|j\rangle\langle\ell|)_B$，因为两侧在每个乘积基向量上的作用相同。由命题 5.8，
$$
\operatorname{Tr}_B(|ij\rangle\langle k\ell|)=\delta_{j\ell}|i\rangle\langle k|,
\qquad
\operatorname{Tr}_A(|ij\rangle\langle k\ell|)=\delta_{ik}|j\rangle\langle\ell|.
$$
由命题 5.4 的线性，对 $B$ 取偏迹时，第一、第二、第五项留下；对 $A$ 取偏迹时，第四、第五项留下。因此
$$
\begin{aligned}
\operatorname{Tr}_B T&=(2-\mathrm{i})|0\rangle\langle1|+|1\rangle\langle1|,\\
\operatorname{Tr}_A T&=-|0\rangle\langle2|+|2\rangle\langle2|.
\end{aligned}
$$
在联合基中，$T$ 只有 $|12\rangle\langle12|$ 一项提供非零对角元，该元为 $1$。两个偏迹也各只有一个非零对角元，且都为 $1$。所以三个迹都是 $1$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 由定义 5.1 的内积公式，$\|\psi\|^2=\|x\|^2+\|y\|^2=1$。在原基中展开 $|\psi\rangle\langle\psi|$，交叉项的 $B$ 因子是 $|f_0\rangle\langle f_1|$ 或 $|f_1\rangle\langle f_0|$，迹都为零。两项对角因子的迹都为 $1$。由命题 5.4 和 5.8，
$$
\operatorname{Tr}_B|\psi\rangle\langle\psi|=|x\rangle\langle x|+|y\rangle\langle y|.
$$

在新基中，$g_+,g_-$ 的范数都为一，内积为 $(1-1)/2=0$。由
$f_0=(g_++g_-)/\sqrt2$、$f_1=-\mathrm{i}(g_+-g_-)/\sqrt2$，有
$$
\psi=z_+\otimes g_++z_-\otimes g_-,\qquad
z_\pm=\frac{x\mp\mathrm{i}y}{\sqrt2}.
$$
对这组基重复求和，得到 $|z_+\rangle\langle z_+|+|z_-\rangle\langle z_-|$。注意内积对第一项共轭线性，因此
$$
|z_\pm\rangle\langle z_\pm|
=\frac12\bigl(
|x\rangle\langle x|+|y\rangle\langle y|
\ \pm\mathrm{i}|x\rangle\langle y|
\ \mp\mathrm{i}|y\rangle\langle x|
\bigr).
$$
两个式子中的交叉项符号相反，相加后只剩 $|x\rangle\langle x|+|y\rangle\langle y|$，与原基的计算一致。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 由命题 5.8，对任一边取偏迹时，$|00\rangle\langle00|$ 留下另一边的 $|0\rangle\langle0|$，$|11\rangle\langle11|$ 留下另一边的 $|1\rangle\langle1|$。因此 $\sigma$ 的两个边缘为 $I_A/2$ 和 $I_B/2$，与例题 5.9 中的 $\rho_\Phi$ 相同。$\rho_\Phi$ 的秩为一。$\sigma$ 在正交向量 $|00\rangle,|11\rangle$ 上的特征值都为 $1/2$，在其正交补上为零，故秩为二，是混合态。

记 $|++\rangle=|+\rangle\otimes|+\rangle$。问题中的联合事件对应投影 $P_+\otimes P_+=|++\rangle\langle++|$。在 $\rho_\Phi$ 下，由单位向量的正交测量规则，概率为
$$
\left|\langle++|\Phi^+\rangle\right|^2
=\left|\frac{1/2+1/2}{\sqrt2}\right|^2
=\frac12.
$$
在 $\sigma$ 下，由第四章的迹测量公式和迹的线性，概率是两项纯态概率的等权平均，即
$$
\frac12\left(\left|\langle++|00\rangle\right|^2
+\left|\langle++|11\rangle\right|^2\right)
=\frac12\left(\frac14+\frac14\right)=\frac14.
$$
边缘相同保证只看一边时的概率相同，例如两态下 $P_+\otimes I_B$ 的概率都是 $1/2$。它并没有规定两边同时得到 $P_+$ 的概率。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 按定义 5.1 的乘积算符规则，题中的联合投影两两正交，其和为
$$
\bigl(P+(I_A-P)\bigr)\otimes\sum_\ell Q_\ell=I_A\otimes I_B.
$$
它们因此构成正交投影测量。不区分 $B$ 的读数，是把所有带有 $A$ 结果 $P$ 的互斥事件的概率相加。用第四章的密度算符测量公式，再用命题 5.3，得到
$$
\begin{aligned}
\sum_\ell\operatorname{tr}\bigl(\rho(P\otimes Q_\ell)\bigr)
&=\operatorname{tr}\bigl(\rho(P\otimes I_B)\bigr)\\
&=\operatorname{tr}\bigl((\operatorname{Tr}_B\rho)P\bigr).
\end{aligned}
$$

对 $\psi_p$，标准乘积基中只有 $|00\rangle$ 和 $|11\rangle$ 有可能读到，概率分别为 $p$ 和 $1-p$。所以 $\Pr(A=0)=p$。若 $p>0$，则
$$
\Pr(A=0\mid B=0)=\frac{\Pr(A=0,B=0)}{\Pr(B=0)}=\frac{p}{p}=1.
$$
若 $p<1$，则 $\Pr(A=0\mid B=1)=0/(1-p)=0$。在 $p=0$ 时，给定 $B=0$ 的条件概率没有定义；在 $p=1$ 时，给定 $B=1$ 的条件概率没有定义。不区分 $B$ 结果的概率 $p$ 在两个端点都仍有定义。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 对 $|\psi\rangle\langle\psi|$ 展开，含有 $|f_j\rangle\langle f_k|$ 的项，其 $A$ 因子为 $|x_j\rangle\langle x_k|$。由命题 5.4 和 5.8，只有 $j=k$ 的项在对 $B$ 取偏迹后留下，故
$$
\rho_A=\sum_j |x_j\rangle\langle x_j|.
$$
记 $L=\operatorname{span}\{x_j\}$。对任意 $z\in\mathcal H_A$，
$$
\langle z,\rho_A z\rangle=\sum_j|\langle x_j,z\rangle|^2.
$$
若 $z\in\ker\rho_A$，这个和为零，所以 $z$ 与每个 $x_j$ 正交，即 $z\in L^\perp$。反过来，若 $z\in L^\perp$，则 $\rho_A z=\sum_j x_j\langle x_j,z\rangle=0$。于是 $\ker\rho_A=L^\perp$，由秩与零空间维数之和等于 $\dim\mathcal H_A$，得到 $\operatorname{rank}\rho_A=\dim L$。

若 $\rho_A$ 是纯态，则它的秩为一，故 $L$ 有单位基向量 $u$。写 $x_j=c_j u$，得到
$$
\psi=u\otimes v,\qquad v=\sum_j c_j f_j.
$$
由定义 5.1 的内积公式，$\|v\|^2=\|\psi\|^2=1$。反过来，若 $\psi=u\otimes v$ 且 $u,v$ 都是单位向量，则联合密度算符为 $|u\rangle\langle u|\otimes|v\rangle\langle v|$。命题 5.8 给出 $\rho_A=|u\rangle\langle u|$，所以它是纯态。证明也包括一边为一维的情形；单位范数保证至少一个 $x_j$ 非零。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 令 $E=\sum_i\lambda_iP_i$ 是它的谱分解，则 $\operatorname{tr}(\rho E)=\sum_i\lambda_i\operatorname{tr}(\rho P_i)$，其中权重非负且和为一。因此该值在 $[\lambda_{\min},\lambda_{\max}]$ 内。选极小、极大特征值各对应的一个单位特征向量，其纯态分别达到区间两端；按任意比例混合这两个纯态，就得到区间内的每一点。若所有概率相同，则 $\lambda_{\min}=\lambda_{\max}=c$，所以 $E=cI$（$0\le c\le1$）；反过来 $cI$ 显然给出恒定概率。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 每个 $E_j$ 为正；其矩阵是 $\frac13\begin{pmatrix}1&\omega^{-j}\\ \omega^j&1\end{pmatrix}$。利用 $1+\omega+\omega^2=0$，三项之和的非对角元抵消而对角元为一，所以是 POVM。输入第一个标准基向量时，每一项概率都是 $(2/3)\cdot(1/2)=1/3$。输入 $\psi_0$ 时，第零项为 $2/3$；对 $j=1,2$ 有 $|\langle\psi_j,\psi_0\rangle|^2=|1+\omega^{-j}|^2/4=1/4$，故概率为 $1/6,1/6$。这个例子没有要求三个向量在同一个二维空间里彼此正交。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 两组测量算符都满足 $M_j^\dagger M_j=I/2$（第二组相同），所以每个结果概率是 $1/2$。记第一个和第二个标准基纯态密度分别为 $\rho_0,\rho_1$。第一组不论得到哪项，都把分子 $\rho_0/2$ 除以概率 $1/2$，条件态仍为 $\rho_0$。第二组在结果 $0$ 时也是 $\rho_0$，在结果 $1$ 时则为 $U\rho_0 U^\dagger=\rho_1$。忽略结果后，第一组平均态仍为 $\rho_0$，第二组平均态为 $(\rho_0+\rho_1)/2=I/2$。因此相同的结果概率连未记录结果后的平均扰动也不唯一决定。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** $E^\dagger=E$，且 $V^\dagger V=I$。若 $P$ 保持 $\operatorname{ran}V$，则 $PV=V(V^\dagger PV)=VE$；由 $P^2=P$，$VE^2=PVE=P^2V=PV=VE$，应用 $V^\dagger$ 得 $E^2=E$。反过来，令 $Q=VV^\dagger$ 为到 $\operatorname{ran}V$ 的正交投影。对任意 $\psi$，
$$
\|(I-Q)PV\psi\|^2
=\langle\psi,V^\dagger P(I-Q)PV\psi\rangle
=\langle\psi,(E-E^2)\psi\rangle .
$$
若 $E^2=E$，这条长度处处为零，所以 $PV\psi$ 在 $\operatorname{ran}V$ 中，得到所需的保持性。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 无论细分再合并还是直接粗测量，「$1$ 或 $2$」的概率都是 $\operatorname{tr}(\rho(P_1+P_2))$，因为两个细结果概率可加；「$3$」概率也相同。给定 $\psi=(e_1+e_2)/\sqrt2$，粗标签「$1$ 或 $2$」的概率为一。若先测三个细结果再忘掉区分，得到 $(|e_1\rangle\langle e_1|+|e_2\rangle\langle e_2|)/2$。若直接测两个粗投影，因 $(P_1+P_2)\psi=\psi$，条件态仍是 $|\psi\rangle\langle\psi|$，其中 $|e_1\rangle\langle e_2|$ 与其共轭项都还在。粗事件概率不能区分两种实现，后续状态却能。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 对输入标准基 $(e_a)$ 取 $K_a=|\phi\rangle\langle e_a|$，则
$$
\sum_a K_a A K_a^\dagger
=\sum_a\langle e_a,A e_a\rangle\,|\phi\rangle\langle\phi|
=\operatorname{tr}(A)|\phi\rangle\langle\phi|.
$$
又 $\sum_a K_a^\dagger K_a=I_n$，故保迹。$\Phi(L_{ab})=\delta_{ab}|\phi\rangle\langle\phi|$，从而 $C_\Phi=I_n\otimes|\phi\rangle\langle\phi|$、秩为 $n$。定理 7.2 表明最少有 $n$ 个非零 Kraus 算符，所以 $n>1$ 时不能只有一个；$n=1$ 时用上面唯一的 $K_1$ 即可。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 共轭 $ZAZ$ 保留对角元、把非对角元变号，故 $\Phi_t$ 保留两对角元、把两非对角元乘以 $1-2t$。两个 Kraus 算符为 $\sqrt{1-t}\,I,\sqrt t\,Z$。按定理 7.2 的列向量编码，这给出两条未归一化 Choi 向量
$$
\sqrt{1-t}(|00\rangle+|11\rangle),\qquad
\sqrt t(|00\rangle-|11\rangle).
$$
它们正交，范数平方为 $2(1-t)$、$2t$，故非零的那些数就是非零特征值。$t=1/2$ 时两个非对角元都被去掉，Choi 秩为 $2$；在 $t=0,1$ 时非对角元并非被去掉，而是分别保持和变号，通道是恒等共轭和 $Z$ 共轭，Choi 秩都是 $1$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 连续两次作用时，第二个布居乘上 $(1-p)(1-q)$，非对角元乘上 $\sqrt{(1-p)(1-q)}$，迹依旧为一。因此过程仍是例题中的形式，合成参数是 $p+q-pq$。直接计算左上元也可见相同结论：转入的量为 $pd+q(1-p)d=(p+q-pq)d$。

一般地，若第一、第二个映射的 Kraus 算符分别是 $K_\ell$、$L_j$，则复合的 Kraus 算符可取 $L_jK_\ell$。它们满足
$$
\sum_{\ell,j}(L_jK_\ell)^\dagger(L_jK_\ell)
=\sum_\ell K_\ell^\dagger\left(\sum_j L_j^\dagger L_j\right)K_\ell
=\sum_\ell K_\ell^\dagger K_\ell=I.
$$
由定理 7.2 与命题 7.3，复合完全正且保迹。这个乘积列表不一定是最短表示。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 对输出效应 $E_j\succeq0$，每项 $K_\ell^\dagger E_jK_\ell$ 都为正，所以反推结果为正。又
$$
\sum_j\Phi^\dagger(E_j)=\sum_\ell K_\ell^\dagger I_m K_\ell=I_n,
$$
所以反推后确为输入 POVM。对任意输入态 $\rho$，
$$
\operatorname{tr}(\Phi(\rho)E_j)
=\sum_\ell\operatorname{tr}(K_\ell\rho K_\ell^\dagger E_j)
=\operatorname{tr}(\rho\,\Phi^\dagger(E_j)).
$$
等式逐项成立，因此不是只匹配某个均值，而是匹配整个结果分布。它没有宣称 $\Phi^\dagger$ 反转了通道，也没有指定任一个测量实现的后验状态。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 转置和 $A\mapsto\operatorname{tr}(A)I/2$ 都正且保迹，$t\in[0,1]$ 的凸组合也正且保迹。在未归一化约定下，两者的 Choi 矩阵分别为交换算符 $F$ 与 $I\otimes I/2$。故 $C_{\Psi_t}=tF+(1-t)I\otimes I/2$。在三维对称子空间上 $F=I$，特征值为 $(1+t)/2$；在一维反对称子空间上 $F=-I$，特征值为 $(1-3t)/2$。前者始终正，后者非负恰在 $t\le1/3$。所以这族映射完全正的范围恰是 $0\le t\le1/3$，端点的反对称特征值为零，仍允许。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 展开 $B_0 A B_0^\dagger+B_1 A B_1^\dagger$，两个交叉项正负相消，余下原来两项。因此通道没变。因 $0<p<1$ 且 $I,Z$ 线性独立，两份 Kraus 列都张成二维空间；Choi 矩阵由这两个独立的展开向量作外积和，秩为二，所以两组都最小。令环境的幺正矩阵 $U=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$，则新扩张是 $(I\otimes U)W$，其互补输出为 $U\Phi^{\rm c}(A)U^\dagger$。变化仅是环境坐标，不是给同一输入换了系统输出。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 令 $d_B=\dim\mathcal H_B$，把输入本来已有的张量分解看成等距扩张，$W(x\otimes y)=x\otimes y$，并取 $\mathcal H_B$ 为环境。其系统边缘是 $\operatorname{tr}_B$，互补输出是 $\operatorname{tr}_A$。在 $B$ 的正交基 $f_j$ 上展开得到 $K_j=I_A\otimes\langle f_j|$；这些矩阵在 Hilbert–Schmidt 内积下两两正交且非零，因为 $\operatorname{tr}(K_i^\dagger K_j)=\dim(\mathcal H_A)\delta_{ij}$。故其 Choi 外积和的秩是 $d_B$，由命题 8.1，环境不能再小。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 第七章定义给 $C_\Phi=I_n\otimes\rho$，秩为 $nr$。若 $\rho=\sum_{j=1}^r\lambda_j|g_j\rangle\langle g_j|$，令环境为 $\mathbb C^r\otimes\mathbb C^n$，用
$$
W\psi=\sum_{j=1}^r\sqrt{\lambda_j}\,g_j\otimes(f_j\otimes\psi)
$$
扩张，其中 $f_j$ 构成环境第一因子的正交基。由 $\sum_j\lambda_j=1$，$W$ 等距。取环境偏迹会得到 $\operatorname{tr}(A)\rho$；反过来取系统偏迹，$g_j$ 的正交性消掉交叉项，环境输出是 $\operatorname{diag}(\lambda_1,\ldots,\lambda_r)\otimes A$。环境维数恰达到下界。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 写 $\rho=\begin{pmatrix}a&b\\\overline b&d\end{pmatrix}$。根据式 (8.3) 的分量计算，
$$
\Phi^{\rm c}(\rho)=
\begin{pmatrix}
a+(1-p)d & \sqrt p\,b\\
\sqrt p\,\overline b & pd
\end{pmatrix}.
$$
纯输入使 $ad=|b|^2$，故此矩阵行列式为 $p(1-p)d^2$。原系统的二阶行列式是 $(a+pd)(1-p)d-(1-p)|b|^2$，同样化为 $p(1-p)d^2$；二者迹也同为一，可独立核对谱相同。这里 $d=|\beta|^2$，所以即使同样的弛豫参数，也要看初态有多少激发。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 两份最小扩张相张量，再把两份环境挪到张量末端，给一份维数 $r_1r_2$ 的环境。另一方面在乘积输入基中，未经归一的最大纠缠向量等于两份对应向量的张量积，差一个因子排列。由第七章 Choi 定义，$C_{\Phi_1\otimes\Phi_2}$ 就是 $C_{\Phi_1}\otimes C_{\Phi_2}$ 经同一个因子置换共轭后的矩阵。因此秩相乘，等于 $r_1r_2$，由命题 8.1 不能再减少。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $J^\dagger J=\gamma I$，所以 $\mathcal L(A)=\gamma(ZAZ-A)$。$Z$ 共轭留下两个对角元，反转两个非对角元的符号，于是对角元固定，非对角元都乘 $e^{-2\gamma t}$。令 $p_t=(1+e^{-2\gamma t})/2$，则
$$
\Phi_t(A)=p_t A+(1-p_t)ZAZ
$$
在四个矩阵单位上的作用一致，便是所求的凸组合。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 对密度矩阵记 $d(t)=\rho_{11}(t)$、$z(t)=\rho_{01}(t)$。逐项代入得到
$$
d'=b-(a+b)d,\qquad z'=-\tfrac12(a+b)z.
$$
因此 $d(t)=d_*+(d(0)-d_*)e^{-(a+b)t}$，其中 $d_*=b/(a+b)$，而 $z(t)=z(0)e^{-(a+b)t/2}$。唯一稳态为 $\operatorname{diag}(a,b)/(a+b)$；占据弛豫速率为 $a+b$，相干则为其一半。当 $a,b>0$，若第 $1$ 能级比第 $0$ 能级高 $\Delta$，Gibbs 态的概率比恰为 $e^{-\beta\Delta}$，所以当且仅当 $b/a=e^{-\beta\Delta}$ 时有给定逆温度的 Gibbs 稳态。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 写 $\lambda=h\gamma>0$。Euler 步固定 $|0\rangle\langle0|$，把 $|1\rangle\langle1|$ 送到 $\lambda|0\rangle\langle0|+(1-\lambda)|1\rangle\langle1|$，两个非对角矩阵单位各乘 $1-\lambda/2$。按 Choi 定义，指定的主子块为
$$
\begin{pmatrix}1&1-\lambda/2\\1-\lambda/2&1-\lambda\end{pmatrix},
$$
其行列式为 $-\lambda^2/4<0$，故不是正半定的。即使步长小到对角转移本身仍保持正概率，这个主子块仍破坏完全正性；精确的半群不等于一步 Euler 更新。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 交换子部分在 $01$ 元上给 $-i\omega\rho_{01}$，退相干给 $-2\gamma\rho_{01}$，所以 $\rho_{01}(t)=e^{-(2\gamma+i\omega)t}\rho_{01}(0)$，$10$ 元是相应共轭，两个对角元固定。Hamilton 共轭 $A\mapsto e^{-itH}A e^{itH}$ 只给 $01$ 元乘 $e^{-i\omega t}$，练习 9.1 的通道只给它乘 $e^{-2\gamma t}$。按四个矩阵单位逐项比较，两个操作可交换，复合正是所求通道。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 由 $\mathsf T^2=\mathrm{id}$，
$$
e^{t(\mathsf T-\mathrm{id})}
=\tfrac12(1+e^{-2t})\,\mathrm{id}+\tfrac12(1-e^{-2t})\,\mathsf T .
$$
两系数对 $t\ge0$ 非负且和为一，故正性、保迹性成立。设 $z=(|01\rangle-|10\rangle)/\sqrt2$，它在 $\Omega$ 的正交补且因子交换矩阵 $F$ 在其上为 $-1$。Choi 二次型为 $-\tfrac12(1-e^{-2t})<0$，因此并不完全正。直接检验生成元时，$C_{\mathcal L}=F-|\Omega\rangle\langle\Omega|$，故 $z^\dagger Q C_{\mathcal L}Q z=-1$，违反必要的压缩正性条件。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** $I/2$ 不变。它满秩，所以由 (10.3)，与具有两个不同对角元的 $J$ 交换的矩阵都必须对角；对角矩阵又自动与 $H,J,J^\dagger$ 都交换。因此固定空间是全部对角矩阵，不止标量。$\operatorname{diag}(1,0)$ 与 $\operatorname{diag}(0,1)$ 分别代入 (9.1) 都不变，是不同的终态候选，不能由命题 10.3 得统一终态。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** 同样有满秩不变态 $I/3$。和 $J$ 交换等价于保持其特征值一的二维子空间和特征值零的一维子空间。因 $H=0,J^\dagger=J$，固定代数就是 $\operatorname{diag}(A,c)$，其中 $A\in M_2(\mathbb C),\ c\in\mathbb C$，复维数五。比如 $E_{12}$ 仍固定，故结合其自伴实部和虚部可以保留第一级与第二级之间的相干读数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** $\mathcal G(E_{12})=i[H,E_{12}]=-iE_{12}$，所以 $T_t(E_{12})=e^{-it}E_{12}$ 不收敛。其 $[0,T]$ 平均为 $(1-e^{-iT})E_{12}/(iT)$，趋零。$I/2$ 满秩且不变，但固定空间还含非标量的两个能级投影；持久旋转并没有违背标量固定空间下的定理。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** $I/2$ 与 $H$ 交换，且 $J$ 自伴，使原耗散作用于 $I/2$ 为零。与 $Z$ 交换的矩阵只能是 $\operatorname{diag}(a,b)$；与交换两个坐标的 $H$ 再交换，要求 $a=b$。所以固定空间只有标量，由命题 10.3 得收敛到 $I/2$。删 $H$ 后停在对角矩阵这一层，两个占据得以保留，标量条件不再成立。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 对 $Y=\operatorname{diag}(a,b,c)$，由 (10.1) 得 $\mathcal G(Y)=\operatorname{diag}(0,0,a+b-2c)$。因此 $X=\operatorname{diag}(1,-1,0)$ 固定，但 $X^2=\operatorname{diag}(1,1,0)$ 的第三分量导数是二。态的第三层占据由 (9.1) 满足 $\dot\rho_{33}=-2\rho_{33}$，所以任何不变态都须 $\rho_{33}=0$，不能满秩。定理所需的满秩假设恰在此处不成立。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** 平衡方程 $p_1=3p_2$ 与归一化给 $\pi=(3/4,1/4)$。用 $p_2=1-p_1$ 得 $\dot p_1=3-4p_1$，故占据偏差乘 $e^{-4t}$。两个总流出率为一和三，(11.2) 的相干模乘 $e^{-2t}$。速率四和二不同。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 起始对角元均为 $1/3$，已经是平衡值。起始非对角元也均为 $1/3$，而各 $d_i=2$、$H=0$，所以所有非对角元为 $e^{-2t}/3$。选 $E_{12}+E_{21}$ 测得期望 $2e^{-2t}/3$ 逐渐消失，但每个能级投影的期望一直是 $1/3$。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 用边权分别除以出发点的 $\pi_i$ 得 $k_{12}=k_{32}=1$、$k_{21}=k_{23}=1/2$，故每级 $d_i=1$。比例坐标中的 $L$ 为
$$
\begin{pmatrix}
-1&1&0\\ 1/2&-1&1/2\\ 0&1&-1
\end{pmatrix}.
$$
常数向量的特征值为零，$(1,0,-1)^{\mathsf T}$ 给 $-1$，$(1,-1,1)^{\mathsf T}$ 给 $-2$，三者独立，故占据谱间隙为一。所有相干的模速率为 $(1+1)/2=1$，包含没有直接相邻跳跃的第一级和第三级。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 原来三种相干速率都为一。$a=(0,1,2)$ 使 $12$ 和 $23$ 的附加率为 $1/2$，$13$ 的附加率为二；所以现在为 $3/2,3/2,3$。对角方程完全不变，占据谱间隙仍为一，没有哪种占据速度改变。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 附加对角项对任意对角元的导数为零，且对角方程只依赖对角元本身，所以相同初态给相同的占据历史。取 $|\psi\rangle=(|1\rangle+|2\rangle)/\sqrt2$，测 $E_{12}+E_{21}$，无附加噪声的模型期望为 $e^{-t}$。有附加噪声时，差值 $a_1-a_2=2$，额外速率二，所以期望为 $e^{-3t}$。两条曲线在 $t>0$ 不同，证明占据观测不足以识别这两个模型。

</div>


## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**解。** 记 $y(t)=N_t\xi$。矩阵指数在有限时间可逆，所以 $y(t)\ne0$。用 $K+K^\dagger=-\sum_jJ_j^\dagger J_j$ 算得
$$
\frac{d}{dt}\log\|y(t)\|=\frac{\langle y,(K+K^\dagger)y\rangle}{2\|y\|^2}
=-\tfrac12\sum_j\|J_j\psi\|^2.
$$
对 $\psi=y/\|y\|$ 求导即得 $\dot\psi=K\psi+\tfrac12\sum_j\|J_j\psi\|^2\psi$。从单位向量出发，解保持单位范数：把右边代入范数平方的导数，在单位球面上两个项恰好相消；上面的归一化表示已经给出球面上的全程解。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**解。** 此时 $N_t=\operatorname{diag}(1,e^{-\gamma t/2})$。令 $S=\rho_{00}+e^{-\gamma t}\rho_{11}$；无事件的概率就是 $S$，条件状态为
$$
S^{-1}\begin{pmatrix}
\rho_{00}&e^{-\gamma t/2}\rho_{01}\\
e^{-\gamma t/2}\rho_{10}&e^{-\gamma t}\rho_{11}
\end{pmatrix}.
$$
从这个演化取一次事件的迹，时间 $\tau$ 的密度是 $\gamma e^{-\gamma\tau}\rho_{11}$。事件后只余基态，而 $J|0\rangle=0$，其后再无事件。故恰一次的概率为 $(1-e^{-\gamma t})\rho_{11}$，若它非零，条件末态为 $|0\rangle\langle0|$。这些概率不依赖非对角元；无事件的条件矩阵仍可能含有相干。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**解。** $N_t=e^{-\gamma t/2}e^{-itH}$，由交换性，任意有序的 $m$ 个时刻对应同一记录算子 $e^{-\gamma t/2}\gamma^{m/2}e^{-itH}U^m$。所以记录密度是常数 $e^{-\gamma t}\gamma^m$，乘单纯形体积得 $e^{-\gamma t}(\gamma t)^m/m!$。只在所条件化的事件概率非零时谈条件律。若 $t>0$ 且这个概率非零，$m\ge1$ 的条件时间密度是 $m!/t^m$；$m=0$ 时是空记录。条件末态为 $e^{-itH}U^m\rho_0(U^\dagger)^m e^{itH}$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**解。** 因 $\sum_jJ_j^\dagger J_j=\gamma I$，两套标签的 $N_t=e^{-\gamma t/2}I$。原本 $J_1|0\rangle=0$、$\|J_2|0\rangle\|^2=\gamma$，首次标签密度分别为 $0,\gamma e^{-\gamma t}$。换基后两向量的范数平方都是 $\gamma/2$，所以两密度都是 $\tfrac\gamma2 e^{-\gamma t}$。取标签和，两套首次时间密度都是 $\gamma e^{-\gamma t}$；$\gamma>0$ 时均无永不发生的概率质量。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**解。** 若 $m=0$，结论就是 $1\le1$。若 $m\ge1$，固定最早的时刻 $0<t_1<\cdots<t_m<t$ 与标签，写 $A=J_{j_m}N_{t_m-t_{m-1}}\cdots J_{j_1}N_{t_1}$。对 $t_m$ 后所有可能记录积分并取迹，所得是 $\operatorname{tr}(\Phi_{t-t_m}(A\rho_0A^\dagger))=\operatorname{tr}(A\rho_0A^\dagger)$。这里用的是保迹性，不要求前缀本身已经归一化。无事件传播为收缩，故末迹不超过 $\|A\|^2\le\prod_\ell\|J_{j_\ell}\|^2$。标签求和得 $\Lambda^m$，时间积分体积为 $t^m/m!$。每个至少发生 $m$ 次的记录恰对应一个这样的前缀，积分即为所求概率。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**解。** 令 $X(t)=e^{t\mathcal L_s}\rho_0$。交换子迹为零，而 $J^\dagger J=\gamma I$，故 $\operatorname{tr}(\mathcal AX)=-\gamma\operatorname{tr}X$；由酉性 $\operatorname{tr}(\mathcal JX)=\gamma\operatorname{tr}X$。于是
$$
\partial_t M_t(s)=\gamma(e^s-1)M_t(s),\qquad M_0(s)=1.
$$
解为 $\exp(\gamma t(e^s-1))$，是 Poisson 矩生成函数；其对数的一、二阶 $s$ 导数在零点都等于 $\gamma t$。证明没有使用 $UH=HU$；该交换性只令第十二章的条件末态计算简化。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**解。** 记 $r=\alpha+\beta$。平衡占据为 $(\alpha/r,\beta/r)$，单向计数给 $b_2=b=\alpha\beta/r$。一次计入的向下事件留下总迹为 $b$ 的基态，经过时间 $u$，激发占据为 $b\,(\beta/r)(1-e^{-ru})$；再乘向下速率，得 $c(u)=b^2(1-e^{-ru})$。代入（13.3）得到方差率
$$
b-\frac{2b^2}{r}=\frac{\alpha\beta(\alpha^2+\beta^2)}{r^3}.
$$
因两速率皆正，它严格介于零和均值率 $b$ 之间。每次计入的事件把系统留在暂不能立即再次计数的状态，对应这里的负关联。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**解。** 写非归一化的带参数占据为 $p_0(t),p_1(t)$，则 $p_1'=-\gamma p_1$，$p_0'=e^s\gamma p_1$，初值 $(0,1)$。先得到 $p_1=e^{-\gamma t}$，积分得 $p_0=e^s(1-e^{-\gamma t})$。矩生成函数
$$
M_t(s)=e^{-\gamma t}+e^s(1-e^{-\gamma t})
$$
对应成功参数 $1-e^{-\gamma t}$ 的 Bernoulli 分布，只有零与一次。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**解。** 额外增益为 $\kappa X$，相应反交换子损失为 $-\kappa X$，故 $\mathcal L$ 不变。但新带参数生成元是 $\mathcal L_s+\kappa(e^s-1)\operatorname{id}$；标量乘恒等超算子与 $\mathcal L_s$ 交换。取指数和迹便得
$$
M_t^{\mathrm{new}}(s)=M_t^{\mathrm{old}}(s)\exp\bigl(\kappa t(e^s-1)\bigr).
$$
计数的边缘分布因此是原分布与独立 Poisson$(\kappa t)$ 的卷积。新计数均值比旧均值大 $\kappa t$；对 $t>0$ 两者不能共用同一个均值。这个例子并不把额外标签定义成仅由无条件演化决定的观测。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**解。** 对任意 $X$，迹的循环性给 $\operatorname{tr}(\mathcal B_1 X)=\operatorname{tr}(RX)$，故 $c(u)=\operatorname{tr}(R\,\Phi_u(\mathcal B_1\rho_*))$。向下单计数时 $R=\alpha|1\rangle\langle1|$，而 $\mathcal B_1\rho_*=(\alpha\beta/r)|0\rangle\langle0|$。两投影正交，得 $c(0)=0$；另一方面 $\operatorname{tr}(\rho_*R^2)=\alpha^2\beta/r>0$。$R$ 读出瞬时速率，$\mathcal B_1$ 还将状态更新为事件后的状态；把后者换成 $R$ 的算符乘法就丢掉了更新。

</div>


## 第十四章

[返回章末习题](14_purification_and_maximal_overlap.md#习题)

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解 14.1。** 秩是 $3$，由偏迹矩阵 $AA^\dagger$ 的秩不能超过 $A$ 的列数，环境维数至少为 $3$。在三维环境取正交基 $f_1,f_2,f_3$，令
$$
\psi=\sqrt{1/2}\,e_1\otimes f_1+\sqrt{1/3}\,e_2\otimes f_2+\sqrt{1/6}\,e_3\otimes f_3.
$$
取偏迹后，各交叉项均乘上 $\langle f_j,f_i\rangle=0$，对角项权重正是 $1/2,1/3,1/6$；第四系统方向没有系数。若将 $f_1,f_2$ 同时换成 $\cos\theta\,f_1+\sin\theta\,f_2$、$-\sin\theta\,f_1+\cos\theta\,f_2$，新环境组仍正交归一，计算逐项相同。因而该维数已足够，且旋转改变联合向量而不改变系统密度矩阵。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解 14.2。** 两个系统密度矩阵均秩一，任何纯化分别为 $u\otimes f$、$v\otimes g$，$f,g$ 是同一环境中的单位向量；这也可由式 (14.1) 的秩一情形读出。于是纯化重叠的模为
$$
|\langle u,v\rangle|\,|\langle f,g\rangle|=\tfrac1{\sqrt2}|\langle f,g\rangle|\le\tfrac1{\sqrt2}.
$$
取 $f=g$ 即达到，故 $F=1/\sqrt2$。环境向量不平行时反会降低重叠；改变环境不可能增加系统内积的模。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解 14.3。** 由 $U=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}$ 得
$$
\sigma=\begin{pmatrix}1/2&1/4\\1/4&1/2\end{pmatrix}.
$$
若 $s_1,s_2$ 为 $M=\sqrt\rho\sqrt\sigma$ 的奇异值，则 $s_1^2+s_2^2=\operatorname{tr}(M^\dagger M)=\operatorname{tr}(\rho\sigma)=1/2$，且 $s_1s_2=|\det M|=\sqrt{\det\rho\det\sigma}=3/16$。故
$$
F^2=(s_1+s_2)^2=\tfrac12+2\cdot\tfrac{3}{16}=\tfrac78,
\qquad F=\sqrt{\tfrac78}.
$$
行列式因子来自两个密度矩阵的正平方根，不是 $\det\rho\,\det\sigma$ 本身。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解 14.4。** 取环境正交基 $f_1,f_2$，令
$$
\psi=(e_1\otimes f_1+e_2\otimes f_2)/\sqrt2,\qquad
\varphi=(e_3\otimes f_1+e_2\otimes f_2)/\sqrt2.
$$
按公式 (14.1) 取偏迹得到题给两状态。联合内积只有系统 $e_2$ 方向贡献，为 $1/2$，而共同对角基中 $\sqrt\rho\sqrt\sigma=\operatorname{diag}(0,1/2,0)$，故 $F=1/2$，所构造者到达最大值。若反而把 $\varphi$ 中两个环境方向对调，则在 $e_2$ 方向两环境向量正交，联合内积变为零，尽管两份偏迹都不改变。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解 14.5。** 联合向量的内积是 $(1-1)/2=0$，两个联合纯态的保真度为零。每个向量的外积取第二因子偏迹时，两条对角项都留下，交叉项因第二因子基向量正交而消失，所以两份输出均为 $I/2$。其正平方根乘积是 $I/2$，迹范数为 $1$。于是对偏迹通道，输出保真度 $1$ 严格大于输入的 $0$；这不是单靠恒保内积的等距变换所能看到的。

</div>

## 第十五章

[返回章末习题](15_trace_distance_and_fidelity_bounds.md#习题)

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解 15.1。** 纯态公式给 $F=|\langle u,v\rangle|=3/5$，$D=\sqrt{1-F^2}=4/5$。写 $\rho=|u\rangle\langle u|$、$\sigma=|v\rangle\langle v|$，以 $E$ 的结果判为 $\rho$，则正确概率是 $\tfrac12\operatorname{tr}(E\rho)+\tfrac12\operatorname{tr}((I-E)\sigma)=\tfrac12(1+\operatorname{tr}(E(\rho-\sigma)))$。命题 15.1 给最大值 $9/10$。这里
$$
X=\rho-\sigma=\tfrac1{25}\begin{pmatrix}16&12i\\-12i&-16\end{pmatrix},
\qquad E=\tfrac12(I+5X/4)=\tfrac1{10}\begin{pmatrix}9&3i\\-3i&1\end{pmatrix}.
$$
$X$ 的两个特征值是 $\pm4/5$，故 $E$ 是正谱投影，在相应的两条方向上特征值恰为 $1,0$；这个效应确实达到最大值。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解 15.2。** 第一对的差矩阵为 $\operatorname{diag}(0,a,-a)$，两个正平方根的乘积为 $\operatorname{diag}(1-a,0,0)$，故 $D=a$、$F=1-a$，这使 $D=1-F$。第二对的差矩阵为 $\operatorname{diag}(2p-1,1-2p)$，平方根乘积的两个对角元都是 $\sqrt{p(1-p)}$。于是
$$
D=|2p-1|,\quad F=2\sqrt{p(1-p)},\quad 1-F^2=(2p-1)^2.
$$
故 $D=\sqrt{1-F^2}$，包括 $p=1/2$ 和 $p=0,1$。当 $0<p<1$ 且 $p\ne1/2$ 时，第二对是不相同的满秩混态，上界取等并非纯态独有。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解 15.3。** 写 $\mathcal H_+,\mathcal H_-,\mathcal H_0$ 为 $X$ 的正、负、零谱子空间，$X_+,X_-$ 为正负部分。等号成立当且仅当
$$
\operatorname{tr}((I-E)X_+)=0,\qquad \operatorname{tr}(EX_-)=0.
$$
这两项各自非负。第一项用正谱特征基展开为正特征值乘以 $\langle u,(I-E)u\rangle$ 的和，所以每个此类 $u$ 被 $(I-E)^{1/2}$ 湮灭，从而 $Eu=u$。对第二项同理，$E$ 在负谱方向取零。由于 $E$ 自伴，$E$ 保持两者的正交补 $\mathcal H_0$，没有联系这些块的非对角项。因此所有最大化效应恰为 $I_{\mathcal H_+}\oplus 0_{\mathcal H_-}\oplus E_0$，其中 $E_0$ 是 $\mathcal H_0$ 上的任意效应；这类效应代回也确实取等号。若 $X=0$，所有效应都可取。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解 15.4。** 令 $Z=\operatorname{diag}(1,-1)$。酉共轭 $Z\rho Z^\dagger$ 保持对角元，将两个非对角元换号，所以所求通道是
$$
\Phi_t(\rho)=\tfrac{1+t}{2}\rho+\tfrac{1-t}{2}Z\rho Z^\dagger .
$$
两系数非负、和为一。又因 $Z|+\rangle=|-\rangle$、$Z|-\rangle=|+\rangle$，两输出在同一 $\{|+\rangle,|-\rangle\}$ 基中的权重分别为 $((1+t)/2,(1-t)/2)$ 及其交换。因此 $D=t$，$F=2\sqrt{(1+t)(1-t)/4}=\sqrt{1-t^2}$。$t=1$ 时保留原本的正交性，$t=0$ 时两输出完全相同。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解 15.5。** 正确概率为
$$
p\operatorname{tr}(E\rho)+(1-p)\operatorname{tr}((I-E)\sigma)
=(1-p)+\operatorname{tr}(EX).
$$
即使 $X$ 不再迹零，正负分解仍给 $\max_E\operatorname{tr}(EX)=\operatorname{tr}X_+$，由正谱投影达到。由 $\operatorname{tr}X=2p-1$ 以及 $\operatorname{tr}X_+=(\|X\|_1+\operatorname{tr}X)/2$，所求为 $(1+\|X\|_1)/2$。当 $\rho=\sigma$，有 $X=(2p-1)\rho$ 及 $\|X\|_1=|2p-1|$，最高正确概率退为 $\max(p,1-p)$，也就是不做测量、始终猜出现机会更高的状态所能达到的数。

</div>

## 第十六章　Choi 支撑面和量子通道的极端点

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

Choi 秩一意味着最小表示只有 $K$，保迹等式给 $K^\dagger K=I$，所以 $K$ 是等距嵌入。唯一一个乘积 $I$ 非零，满足定理 16.3。比如
$$
K=\begin{pmatrix}1&0\\0&0\\0&1\end{pmatrix}
$$
把 $\mathbb C^2$ 等距送进 $\mathbb C^3$ 的第一和第三坐标，但 $KK^\dagger=\operatorname{diag}(1,0,1)\ne I_3$，不能是幺正矩阵。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

Choi 支撑是 $S=\operatorname{span}\{|00\rangle,|11\rangle\}$，并且在这组有序基下原矩阵为 $I_2$。任一支撑于此的自伴矩阵取输出偏迹后只保留两个对角元，因此最小面中的矩阵恰为
$$
\begin{pmatrix}1&c\\\overline c&1\end{pmatrix},\qquad |c|\le1.
$$
这是一个复平面上的闭圆盘。边界 $c=e^{i\theta}$ 给秩一矩阵，等于 $w w^\dagger$，其中 $w=|00\rangle+\overline c\,|11\rangle$。相应的通道是由 $\operatorname{diag}(1,\overline c)$ 作幺正共轭。特别地，$c=1,-1$ 对应恒等和 $Z$ 共轭；它们的中点 $c=0$ 就是完全去相干。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

$p=0$ 时只剩恒等通道，Choi 秩一。$p>0$ 时两算符独立，四个乘积为
$$
\operatorname{diag}(1,1-p),\quad
p\,|1\rangle\langle1|,\quad
\sqrt p\,|0\rangle\langle1|,\quad
\sqrt p\,|1\rangle\langle0|.
$$
前两项独立张成对角部分，后两项分别占据不同非对角方向，所以即使 $p=1$ 也线性独立。整段参数都是极端通道。$p=1$ 时输出固定为 $\operatorname{tr}(A)|0\rangle\langle0|$，不可逆，却恰是例 16.4 的纯态制备；凸集合的极端性与逆映射的存在没有蕴含关系。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

支撑上全部自伴矩阵构成实维数 $3^2=9$ 的空间。输出偏迹的像属于 $2\times2$ 自伴矩阵空间，实维数至多四，所以核至少有 $9-4=5$ 维。取这个核内的任意 $H$；当它的算符范数小于 $C$ 在支撑上的最小特征值时，$C+H$ 仍正且保迹。因此整个核的小开球都留在最小面内，而不仅是事先挑出的五条线。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

取 $B=\operatorname{diag}(1,-1)$。两列都等于 $w=\operatorname{vec}(I)/\sqrt2$，故 $WBW^\dagger=w w^\dagger-w w^\dagger=0$，输出偏迹当然也为零。这个核来自列的冗余，不能给出 $C$ 本身的非零扰动。用一列 $K=I$ 后，唯一乘积 $I$ 独立，结论仍是恒等通道为极端点。

</div>

## 第十七章　量子位的幺正混合和高维反对称反例

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

把三个对角元放入（17.1），得到 $(p_0,p_x,p_y,p_z)=(2/5,2/5,1/5,0)$。因此只需恒等、$\sigma_x$ 与 $\sigma_y$ 的共轭，分别给所列权重。正权的三个 Choi 向量彼此正交，Choi 秩恰为三；每个幺正共轭的 Choi 秩是一，所以任何幺正混合都至少需要三项。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

Bloch 球的像不出单位球恰当且仅当 $|t|\le1$，因为最大坐标伸缩就是 $|t|$。而（17.1）给
$$
(p_0,p_x,p_y,p_z)=((1+2t)/4,\ 1/4,\ 1/4,\ (1-2t)/4).
$$
四数非负等价于 $|t|\le1/2$，该区间严格窄于只要求单系统上正的范围。在 $t=\pm1/2$ 时恰有一项为零、其余三项为正，Choi 秩为三。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

$T$ 是先乘 $D=\operatorname{diag}(1/2,1/2,0)$，再绕第三轴正向转九十度。前者的权重为 $(1/2,1/4,1/4,0)$。取 $U=\exp(-i\pi\sigma_z/4)$ 实现该旋转，所求映射就是
$$
\tfrac12\operatorname{Ad}_{U}
+\tfrac14\operatorname{Ad}_{U\sigma_x}
+\tfrac14\operatorname{Ad}_{U\sigma_y}.
$$
这里给旋转选定了正负号：它把第一轴送向第二轴、把第二轴送向第一轴的反向。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

三个完全匹配是 $(12,34)$、$(13,24)$、$(14,23)$。对每组 $(ij,kl)$ 用 $U_{+}=B_{ij}+B_{kl}$ 与 $U_{-}=B_{ij}-B_{kl}$。两矩阵都幺正，在两个块作用为带符号的旋转；平均两份共轭恰保留本匹配的两个同块项。再对三组平均，就给每一对的 Kraus 项系数 $1/3$，正是 $\Psi_4$。共六份，各占 $1/6$。其 Choi 支撑等于六维反对称空间，任何少于六个秩一 Choi 矩阵的和都不够。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

先用 $\operatorname{tr}\Psi_d(A)=\operatorname{tr}A$ 并再算一次转置，得到
$$
\Psi_d^2(A)=\frac{A+(d-2)\operatorname{tr}(A)I_d}{(d-1)^2}.
$$
写 $\mathcal D(A)=\operatorname{tr}(A)I_d/d$。它本身是幺正混合：先平均所有对角 $\pm1$ 符号共轭以消去非对角元，再平均所有坐标排列共轭，使每个对角位置等于原迹除以 $d$。先后两次有限混合等于对幺正乘积的一次有限混合。上式是 $\tfrac1{(d-1)^2}\operatorname{id}+\bigl(1-\tfrac1{(d-1)^2}\bigr)\mathcal D$，因为 $d(d-2)=(d-1)^2-1$。两权非负且和为一，故结论对所有 $d\ge2$ 成立。

</div>

## 第十八章　相对熵与 Gibbs 变分

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

$\rho$ 是纯态，故 $\operatorname{tr}\rho\log\rho=0$。因 $\sigma$ 正定，$D(\rho\Vert\sigma)=-v^\dagger(\log\sigma)v=-(\log(3/4)+\log(1/4))/2=\tfrac12\log(16/3)$。反向时 $\sigma$ 支撑是整个二维空间，而 $\rho$ 只有一维支撑，不包含，故 $D(\sigma\Vert\rho)=+\infty$。这示范两参数的不同方向会产生完全不同的值。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

设两纯态为 $\rho_1,\rho_2$，在对应基中混合态对角为 $p,1-p$。各纯态熵零，且 $D(\rho_1\Vert\bar\rho)=-\log p$，$D(\rho_2\Vert\bar\rho)=-\log(1-p)$。代入 (18.4) 得 $S(\bar\rho)=-p\log p-(1-p)\log(1-p)$。此函数对 $p$ 的导数为 $\log((1-p)/p)$，二阶导数负，故唯一最大点 $p=1/2$，最大值 $\log2$。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

对第二因子取偏迹，纯态投影的交叉项 $|00\rangle\langle11|$ 与其共轭都消失（第二因子的交叠为零），留下 $\rho_A=I_2/2$，同理 $\rho_B=I_2/2$。联合态纯，$S(\rho_{AB})=0$，两个边缘的熵各为 $\log2$。乘积边缘是 $I_4/4$，故 $D(\rho_{AB}\Vert I_4/4)=\log4-S(\rho_{AB})=2\log2$，与左侧 $2\log2$ 吻合且严格大于零。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

记 $X=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$，$Z_0=\operatorname{diag}(1,-1)$。令 $a=\log(\sqrt3/4)$、$b=\tfrac12\log3$，则 $\log\sigma+H=aI+bZ_0+hX$。由于 $X^2=Z_0^2=I,XZ_0+Z_0X=0$，矩阵 $B=bZ_0+hX$ 平方为 $r^2I$，$r=\sqrt{b^2+h^2}$。将指数幂级数奇偶项分开，得到 $e^{aI+B}=e^a(\cosh r\, I+(\sinh r/r)B)$。故迹是 $2e^a\cosh r$，变分最大值为 $a+\log(2\cosh r)$，唯一最大者
$$
 \tau=\frac12\left(I+\frac{\tanh r}{r}(bZ_0+hX)\right).
$$
当 $h\ne0$ 时它一般不是对角矩阵，仍服从原 Gibbs 公式。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

选 $\beta=\Delta^{-1}\log((1-q)/q)$，允许正负，然后 $\tau=e^{-\beta E}/\operatorname{tr}e^{-\beta E}=\operatorname{diag}(1-q,q)$，满足给定平均能量。对所有同平均能量的态，变分原则给 $S(\rho)-\beta q\Delta\le S(\tau)-\beta q\Delta$，等号只有 $\rho=\tau$。所以最大熵为 $-(1-q)\log(1-q)-q\log q$，唯一达到者正是该对角态。$q>1/2$ 时参数 $\beta$ 为负，没有影响有限维指数与变分结论。

</div>

## 第十九章　联合凸性、数据处理与强子可加性

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

压缩 $V^\dagger A V=2$，故其逆为 $1/2$；$A^{-1}=\tfrac13\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)$，压缩逆得 $2/3>1/2$。原矩阵特征值为一和三，对应方向 $(1,-1)/\sqrt2,(1,1)/\sqrt2$。第一坐标向量在两个方向上的平方权都为 $1/2$，故 $V^\dagger(-\log A)V=-\tfrac12\log3$。而 $-\log(V^\dagger AV)=-\log2<-\tfrac12\log3$，因为 $4>3$。两处严格方向均与引理一致。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

记 $\tau=\mathcal E(\rho)$。若某对角元素为零，半正定性意味着其对应基向量在 $\rho$ 的核中，所以 $\operatorname{supp}\rho\subseteq\operatorname{supp}\tau$。在该支撑上，$\log\tau$ 对角，于是 $\operatorname{tr}(\rho\log\tau)=\operatorname{tr}(\tau\log\tau)$（逐对角元素相同），得到所需恒等式。题中 $\tau=I_2/2$，而 $\rho$ 的特征值是 $1/2+c,1/2-c$，所以差为
$$
 \log2+(1/2+c)\log(1/2+c)+(1/2-c)\log(1/2-c).
$$
按定理 18.1，等号 $\rho=\tau$ 恰为 $c=0$，端点处的零对数项按零处理。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

偏迹前相对熵为 $D(\rho_A\Vert\sigma_A)+D(\rho_B\Vert\sigma_B)$，偏迹后为 $D(\rho_A\Vert\sigma_A)$。因均有限，损失正好是 $D(\rho_B\Vert\sigma_B)$，非负且恰在被舍弃的两因子态完全相同时为零。这是乘积态的完整等号条件，不声称覆盖一般纠缠联合态的等号情形。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

联合态纯，故 $S(ABC)=0$。取一因子偏迹后，两个交叉项消失，$\rho_{AB}$ 与 $\rho_{BC}$ 都是两正交纯基向量 $|00\rangle,|11\rangle$ 的等权混合，其非零特征值各为 $1/2,1/2$，故两个熵各为 $\log2$。$B$ 的态为 $I_2/2$，熵也是 $\log2$。因此左侧 $2\log2$、右侧 $\log2$，差 $\log2>0$，不等式严格。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

映射 $\Phi(M)=\sum_j\operatorname{tr}(P_jM)|j\rangle\langle j|$ 是完全正且保迹的：对每个投影空间取一组正交基 $u_{j,b}$，取 Kraus 矩阵 $K_{j,b}=|j\rangle u_{j,b}^\dagger$；于是 $\sum K_{j,b}^\dagger K_{j,b}=\sum P_j=I$，展开得该映射。其两个输出是对角概率矩阵，故 (19.4) 变为 $\sum_{j:p_j>0}p_j\log(p_j/q_j)\le D(\rho\Vert\sigma)$。如果某项 $q_j=0<p_j$，左侧为正无穷，定理迫使原对的相对熵也无穷。若 $p_j=q_j=0$，该项不参与求和。这保持了支撑约定，而不是尝试给 $\log0$ 一个有限数值。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** Hadamard 基中每个向量在标准基的两个坐标的模平方都是 $1/2$，故 $c=1/2$。标准基测量得分布 $(u,1-u)$，记 $h(u)=-u\log u-(1-u)\log(1-u)$，则 $H(X)=h(u)$。在 Hadamard 基，两概率均为 $u/2+(1-u)/2=1/2$，故 $H(Z)=\log2$。原态的本征值为 $u,1-u$，所以 $S(\rho)=h(u)$。于是
$$
 H(X)+H(Z)=h(u)+\log2=S(\rho)-\log c.
$$
包括端点纯态 $u=0,1$，最大重叠界均取等号。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $\cos^2(\pi/6)=3/4$，$\sin^2(\pi/6)=1/4$，故 $c=3/4$。输入是纯态 $x_1$，所以 $S(\rho)=H(X)=0$，最大重叠界为 $-\log(3/4)=\log(4/3)$。实际另一个基测量的两个概率为 $3/4,1/4$，因此
$$
 H(X)+H(Z)=-\tfrac34\log(3/4)-\tfrac14\log(1/4)
 =\log(4/3)+\tfrac14\log3.
$$
最后一项严格为正，故不等式严格。这里实际非零结果概率不全相等，不能把最不意外的单个结果的负对数当成整个分布的熵。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** Fourier 基与标准基互无偏，$c=1/3$。原态对角，$H(X)=S(\rho)=\frac12\log2+\frac13\log3+\frac16\log6$。每个 Fourier 基结果概率为原三个权重之和乘 $1/3$，故 $H(Z)=\log3$。实际熵和为
$$
 \log3+\tfrac12\log2+\tfrac13\log3+\tfrac16\log6
 =S(\rho)+\log3.
$$
恰达到 (20.4) 的下界。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 标准基读数概率是 $(1/2,1/2)$。Hadamard 两向量分别是该矩阵的特征向量，本征值为 $1/2+3/10=4/5$ 和 $1/2-3/10=1/5$。所以
$$
 H(X)=\log2,\qquad
 H(Z)=S(\rho)=-\tfrac45\log(4/5)-\tfrac15\log(1/5).
$$
两基最大重叠 $c=1/2$，熵和为 $S(\rho)+\log2$，恰达到下界。这是 Z 基对角而 X 基非对角的取等例，说明取等并不必须要求 X 基中的相干项为零。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 对任意固定 $i$，根据正交基完备性，
$$
 \sum_{j=1}^d|\langle z_j|x_i\rangle|^2=1.
$$
这 $d$ 个非负数的平均值为 $1/d$，其中最大值至少为 $1/d$，而全局最大值 $c$ 不小于任何一列最大值，故 $c\ge1/d$。若 $c=1/d$，则每一列的每一项都不超过其平均值，而总和仍为一；如果任何一项严格小于 $1/d$，就使列总和严格小于一。因此每一项均等于 $1/d$，两基互无偏。反过来，互无偏定义本身给出 $c=1/d$。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 对乘积态，去相干只作用在 A 上，$\rho_{XB}=\mathcal X(\rho_A)\otimes\rho_B$。张量积的特征值为两个因子特征值的所有乘积，故其熵等于两个因子熵之和；即时得到
$$
 H(X|B)=S(\mathcal X(\rho_A))+S(\rho_B)-S(\rho_B)=H(X).
$$
同理 $H(Z|B)=H(Z)$。此外 $S(A|B)=S(\rho_A)+S(\rho_B)-S(\rho_B)=S(\rho_A)$。所以 (21.2) 退化为 $H(X)+H(Z)\ge S(\rho_A)-\log c$，与第20章的最大重叠界一致。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** 联合纯态 $|\Phi\rangle=(|00\rangle+|11\rangle)/\sqrt2$，标准基的两种测量结果各概率一半，B 对应归一化条件态为 $|0\rangle,|1\rangle$。Hadamard 基的两个结果同样各概率一半，其对应 B 条件态为 $(|0\rangle+|1\rangle)/\sqrt2$ 和 $(|0\rangle-|1\rangle)/\sqrt2$。四个列出的条件态各为纯态，熵均零；B 边缘为 $I/2$，熵为 $\log2$。所以由 (21.1)，两个条件熵均为 $\log2+0-\log2=0$。联合态纯，$S(A|B)=-\log2$，两基 $c=1/2$，所以 (21.2) 右端也为零，恰取等号。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 联合态为 $\tfrac12|00\rangle\langle00|+\tfrac12|11\rangle\langle11|$。标准基的读数各概率一半，B 条件态为 $|0\rangle\langle0|$ 与 $|1\rangle\langle1|$，故 $H(X|B)=\log2-\log2=0$。Hadamard 读数也各概率一半，但是每个未归一化 B 块为 $I/4$，归一化后都等于 $I/2$。于是
$$
 H(Z|B)=\log2+\log2-\log2=\log2.
$$
联合熵与 B 边缘熵均为 $\log2$，故 $S(A|B)=0$。左端熵和为 $\log2$，右端 $0-\log(1/2)=\log2$，仍取等号。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** B 边缘为 $\operatorname{diag}(p,1-p)$，记其熵为 $h(p)$。标准基测量的读数概率为 $p,1-p$，条件 B 态是两种标准基纯态，故 $H(X|B)=h(p)+0-h(p)=0$。量子联合态纯，所以 $S(A|B)=-h(p)$。若 A 测量 Hadamard 基，两种结果概率各为一半，B 的归一化条件向量分别为
$$
 \sqrt p|0\rangle+\sqrt{1-p}|1\rangle,\qquad
 \sqrt p|0\rangle-\sqrt{1-p}|1\rangle .
$$
它们均为纯态（一般不正交），故 $H(Z|B)=\log2-h(p)$。总条件熵和为 $\log2-h(p)$，而 $c=1/2$，定理的右端同样为 $-h(p)+\log2$。因此不只最大纠缠情形，任何这样的 Schmidt 基与 Hadamard 基组合都达到条件熵界。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 在 B 标记的正交基中，联合态的各块为 $p_b\rho_A^b$，所以按分块谱计算有
$$
 S(\rho_{AB})=H(p_b)+\sum_b p_b S(\rho_A^b),\qquad
 S(\rho_B)=H(p_b).
$$
同样，测 X 后各 B 块为 $p_b\mathcal X(\rho_A^b)$，故
$$
 S(\rho_{XB})=H(p_b)+\sum_b p_b H(X;\rho_A^b).
$$
相减即给所需两个式子；Z 的条件读数熵也按同样方法加权。对每个 $b$ 应用 (20.3) 的最大重叠界
$$
 H(X;\rho_A^b)+H(Z;\rho_A^b)\ge S(\rho_A^b)-\log c.
$$
再乘 $p_b$ 求和，用概率和为一得到 $H(X|B)+H(Z|B)\ge S(A|B)-\log c$。此直接平均法依赖 B 的标记正交且整个联合态块对角，不能替代任意量子关联情形的算子证明。

</div>
