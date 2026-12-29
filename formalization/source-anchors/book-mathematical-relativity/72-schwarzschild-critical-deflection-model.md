# #h-7ecb7c06ad94e814 临界散射的模型积分与冲击参数


命题 #h-95662d11f9ab4d39（奇异项与连续剩余，课文命题 17.1）。沿用 @h-1cf6daef4bd6b77c 的外根散射，令 $\delta=2-3h>0$。有 $\Phi/2=\log(4/\delta)+2\log[2/(1+1/\sqrt3)]+o(1)$，其中后一项来自扣去模型奇异项后的真实积分极限。

习题 #h-a03de0ba2c87d110（习题 17.1）。求临界冲击参数和实际冲击参数的平方比，并不经对数展开推导 $\epsilon=b/b_c-1$ 的首个非零系数和余项。

解答 #h-c82eeda1f7de65b6（对应 @h-a03de0ba2c87d110）。有 $(b_c/b)^2=1-3\delta^2/4+\delta^3/4$。平方根有理化给 $\epsilon=q/[\sqrt{1-q}(1+\sqrt{1-q})]$，其中 $q=3\delta^2/4-\delta^3/4$，故 $\epsilon=3\delta^2/8+O(\delta^3)$。

习题 #h-c5840894d6f699c9（习题 17.2）。对固定 $0<a\le1$，求从 $0$ 到 $a$ 的模型积分及其对数和常数项。

解答 #h-20bc5f313acd5576（对应 @h-c5840894d6f699c9）。模型积分为 $2\operatorname{arsinh}\sqrt{a/\delta}=2\log[(\sqrt a+\sqrt{a+\delta})/\sqrt\delta]$；当 $\delta\downarrow0$，其渐近式为 $-\log\delta+\log(4a)+o(1)$。
