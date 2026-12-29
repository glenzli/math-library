# #h-5d981e56e5391c44 速度变换与未来时向

教材来源为 Git 修订 `37c3c1b29ead8fc126872ee508b73188422f7a03` 的 `books/mathematical-relativity/02_timelike_curves_and_proper_time.md`。使用 @h-b56c8272bc809b26 的二次型和 @h-af0b8c8af4c2d244 的未来类时条件。

习题 #h-2c82f9eb04b08b48（速度参数与时向条件）：给定 $|\beta|<1$，记 $\lambda=1/\sqrt{1-\beta^2}$。证明实际实线性映射
$$
L_\beta(t,x)=\bigl(\lambda(t-\beta x),\lambda(x-\beta t)\bigr)
$$
满足 @h-beb1c2ee9fe7ea6d 中保持二次型与保持未来时向的两个条件。再判断单独的二次型保持条件能否保证未来指向类时曲线的像仍属于该类，并给出理由。

解答 #h-dc866f7c8faac1fa（对应 @h-2c82f9eb04b08b48）：对 $(H,K)=L_\beta(h,k)$，两个零坐标分别等于 $\lambda(1-\beta)(h+k)$ 与 $\lambda(1+\beta)(h-k)$。两个倍率都为正，且 $\lambda^2(1-\beta^2)=1$，故零坐标之积不变，两个分量为正的未来类时锥也被保持。反例 $L=-I$ 保持二次型，却把 $(1,0)$ 变成 $(-1,0)$，并把 $[0,1]$ 上未来指向类时曲线 $(s,0)$ 送成过去指向的 $(-s,0)$。
