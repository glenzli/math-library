# 第三十六章　微分改了一点，怎样继续消去可缩链块

链复形里的一对可缩方向，可以在选定坐标后一起删掉。但若原微分又添上跨过滤层的一些项，旧删法的包含和投影往往都不再是链映射。本章将这些误差用有限级数逐次补回来。最终小复形的微分会透过被消去的方向折返数次，而不是简单地把新矩阵的主对角块留下。下面把这个有限级数的每个符号算清楚，再用一个两项复形核对实际的矩阵消去。

## 36.1　先固定同伦的符号与边条件

用同调次数，微分降一，链同伦升一。设链复形 $(C,d)$ 与较小复形 $(K,d_K)$ 有链映射 $i:K\to C$、$p:C\to K$，并有 $h:C\to C$（次数 $+1$），满足
$$
  pi=1,\qquad dh+hd=1-ip,\qquad hi=0,\quad ph=0,\quad h^2=0 .
\tag{36.1}
$$
例如在域上分解 $C_j=B_j\oplus H_j\oplus A_j$，其中 $B_j$ 为边界、$H_j$ 代表同调、$A_j$ 补上循环空间。$d:A_j\to B_{j-1}$ 是同构，令 $h$ 在 $B_{j-1}$ 上取这个逆，在其余两项上为零；取 $K=H$，$i,p$ 为包含与投影即可逐块核验。若要同时保留过滤，还须另行检查 $i,p,h$ 真的保过滤，不能假定任意选的分解均有这个性质。

现在设有有限递增过滤 $0=F_{-1}\subset F_0\subset\cdots\subset F_N=C$，并设 $d,i,p,h$ 保相关过滤。次数 $-1$ 的 $\delta:C\to C$ 严格降过滤，且 $D=d+\delta$ 满足 $D^2=0$。于是 $\delta h,h\delta$ 均幂零，$1+\delta h$ 和 $1+h\delta$ 的逆都是有限交替和。不需要任何分析意义的收敛半径。

## 36.2　先导出一个交换式，再代回四条链公式

令
$$
        A=(1+\delta h)^{-1}\delta
            =\delta(1+h\delta)^{-1}.
\tag{36.2}
$$
两式相等，因为 $(1+\delta h)\delta=\delta(1+h\delta)$。特别地，$\delta=A+\delta hA=A+Ah\delta$。

**定理 36.1（有限过滤扰动）。** 令
$$
 \begin{aligned}
   D_K&=d_K+pAi,           & I&=i-hAi,\\
   P&=p-pAh,              & H&=h-hAh .
 \end{aligned}
\tag{36.3}
$$
则 $D_K^2=0$，$I,P$ 为新链映射，并且 $PI=1$、$DH+HD=1-IP$。新数据还满足 $HI=PH=H^2=0$。所以 $D_K$ 给出 $(C,D)$ 的保过滤链同伦缩减。

**证明。** 首先由 $D^2=0$ 得 $d\delta+\delta d=-\delta^2$。对 $A=\delta-\delta hA$ 两侧应用次数为负一的反交换式，并以 $dh=1-ip-hd$ 化简：
$$
 \begin{aligned}
   dA+Ad
       &= -\delta^2+\delta(dh)A+\delta^2hA-\delta hAd\\
       &= -\delta ipA-\delta h(dA+Ad).
 \end{aligned}
$$
第二行用 $\delta A+\delta^2hA=\delta^2$，移项得
$$
                          dA+Ad=-AipA .
\tag{36.4}
$$
接下来从 $DI=i d_K+A i-dhAi$ 出发，代入 $dh=1-ip-hd$，得 $DI=i d_K+ipAi+h dAi$。式 (36.4) 给 $dAi=-Ai(d_K+pAi)$，因此 $DI=ID_K$。同理
$$
       PD=d_Kp+pA-pAhd
                  =d_Kp+pAip+pAdh=D_KP ,
$$
其中最后一步用 $pAd=-d_KpA-pAipA$。由式 (36.1) 立即展开得 $PI=1$；故 $D_K^2=PD^2I=0$。

最后，把 $H$ 的定义代入 $DH+HD$，将 $\delta h-\delta hAh$ 和 $h\delta-hAh\delta$ 分别收成 $Ah,hA$，便得
$$
 \begin{aligned}
  DH+HD&=1-ip+Ah+hA-dhAh-hAhd\\
       &=1-ip+ipAh+hAip+h(dA+Ad)h\\
       &=1-ip+ipAh+hAip-hAipAh
        =1-IP.
 \end{aligned}
$$
$HI,PH,H^2$ 的每项都有 $hi,ph$ 或 $h^2$ 因子，故都为零；所有式中的新项严格降过滤，保过滤也随之成立。$\square$

## 36.3　一个两阶补偿项已经足够改变答案

展开 $pAi$，新的小微分比旧微分多出
$$
             p\delta i-p\delta h\delta i+
                       p\delta h\delta h\delta i-\cdots .
\tag{36.5}
$$
每项从小复形进入大复形，若直接投影没有贡献，还可用 $h$ 把到达的边界送回其配对方向，再由 $\delta$ 继续下降。负号来自我们的约定 $dh+hd=1-ip$，不是为了和任何单独例子对齐临时加的。

例如 $d u_1=v_1$ 配成可缩块，$u_0,v_0$ 留在小复形；将 $u_0$ 放在过滤二，$u_1,v_1$ 放在过滤一，$v_0$ 放在过滤零。设 $\delta u_0=a v_1+b v_0$、$\delta u_1=c v_0$。小微分不是只读出 $b$，而是 $u_0\mapsto(b-ac)v_0$。直接改造代表也给同样结果：$D(u_0-a u_1)=(b-ac)v_0$。下一章将把这个折返放大到合法的任意多步。更一般的基本扰动引理可与 [Lambe 的同调扰动论文](https://www.sciencedirect.com/science/article/pii/S074771710880140X) 对照；本章只用有限过滤。

## 习题

<div data-mb-exercise="ch36-ex01">

**练习 36.1。** 在有理数上，取 $C_1=\langle u,w\rangle,C_0=\langle v\rangle$，$du=2v,dw=0$。写出到只含 $w$ 的小复形的 $i,p,h$，直接核对式 (36.1)。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2。** 若过滤的顶层是 $F_N$，证明 $(\delta h)^{N+1}=(h\delta)^{N+1}=0$，并写出式 (36.2) 的有限展开。说明为什么 $A$ 自身仍严格降过滤。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3。** 对两阶补偿例子给 $a=2,b=11,c=3$。求小复形的微分和 $I(u_0)$；再用消去 $v_1$ 的原矩阵计算独立核对。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4。** 不引用定理的边条件部分，直接从式 (36.3) 验证 $HI=0$ 和 $H^2=0$，指出原来的哪两项边条件被使用。

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5。** 取旧微分为零、$K=C$、$i=p=1,h=0$。构造一个严格降过滤的 $\delta$，使候选公式给出的 $D_K$ 不是微分。哪一项假设因此不能删除？

</div>

[本章习题解答](SOLUTIONS.md#第三十六章)
